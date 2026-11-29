#!/bin/bash
# Run the catalogue stages of refresh.sh on new entries only and merge them into the
# result files (rows replaced by name). <= 3 processes, nice 19.
#     bash benchmarks/tool-comparison/add-entries.sh "Nucci,Abd-el-Malek,Broadbridge"
# ONLY: comma separated, the catalogue entries whose names contain one.
ONLY=$1
cd /home/tapir/research-disk/delierium
D=benchmarks/tool-comparison
export WOLFRAMSCRIPT_KERNELPATH=/opt/Wolfram/WolframKernel LC_ALL=C
stage() { echo "STAGE $1 $(date +%H:%M:%S)" >> $D/stages-add.log; }
N="nice -n 19"
G="sympy-extras @ git+https://github.com/Upabjojr/sympy-extras@fbca643a"
# merge FILE NEW [KEY...]: rows of NEW replace those of FILE with the same key, meta rows dropped
merge() {
  python3 - "$@" <<'PY'
import json, sys
file, new, *key = sys.argv[1:]
key = key or ["name"]
rows = lambda f: [json.loads(l) for l in open(f) if l.strip()]
k = lambda r: tuple(r.get(x) for x in key)
add = [r for r in rows(new) if r.get("suite") != "meta"]
keys = {k(r) for r in add}
keep = [r for r in rows(file) if k(r) not in keys]
with open(file, "w") as fh:
    fh.writelines(json.dumps(r, default=str) + "\n" for r in keep + add)
print(file, len(keep), "+", len(add))
PY
}
stage sympy-catalog
$N uv run --quiet --with sympy-extras==0.0.2 python benchmarks/sympy_symmetries.py run --out $D/sympy-catalog-new.jsonl --jobs 3 --timeout 60 --suites catalog --tools sympy_all,deli_janet,deli_gens,sympy_gens --only "$ONLY" > $D/sympy-catalog-new.log 2>&1
merge $D/sympy-catalog.jsonl $D/sympy-catalog-new.jsonl name tool
stage extras-catalog
$N uv run --quiet --with "$G" python benchmarks/sympy_symmetries.py run --out $D/extras-catalog-new.jsonl --jobs 3 --timeout 60 --suites catalog --tools extras,extras_gens --only "$ONLY" > $D/extras-catalog-new.log 2>&1
merge $D/sympy-catalog.jsonl $D/extras-catalog-new.jsonl name tool
stage blad
names=$(uv run --quiet python -c "
import sys; sys.path.insert(0, 'tests')
from symmetry_catalog import CATALOG
print('\n'.join(e.name for e in CATALOG if any(o in e.name for o in sys.argv[1].split(','))))" "$ONLY")
readarray -t NAMES <<< "$names"
$N env PYTHONPATH=. uv run --quiet --with DifferentialAlgebra python benchmarks/blad_crosscheck.py --workers 3 --timeout 300 --out $D/blad "${NAMES[@]}" > $D/blad-new.log 2>&1  # merges blad.partial into blad.jsonl
stage symmgrp
$N uv run --quiet python benchmarks/symmgrp_symmetries.py --only "$ONLY" --timeout 120 --out $D/symmgrp-new.jsonl > $D/symmgrp-new.log 2>&1
merge $D/symmgrp.jsonl $D/symmgrp-new.jsonl
for t in reduce relie dimsym spde; do
  stage $t
  $N uv run --quiet python benchmarks/${t}_symmetries.py run --only "$ONLY" --jobs 2 --timeout 120 --raw $D/$t-raw-new.jsonl > $D/$t-run-new.log 2>&1
  $N uv run --quiet python benchmarks/reduce_symmetries.py compare $D/$t-raw-new.jsonl --jobs 3 --timeout 120 --memory 6 --out $D/$t-new.jsonl > $D/$t-compare-new.log 2>&1
  merge $D/$t-raw.jsonl $D/$t-raw-new.jsonl
  merge $D/$t.jsonl $D/$t-new.jsonl
done
stage mathlie
$N uv run --quiet python benchmarks/mathlie_symmetries.py run --only "$ONLY" --isolated --jobs 2 --timeout 120 --memory 8 --output $D/mathlie-new.jsonl > $D/mathlie-run-new.log 2>&1
$N uv run --quiet python benchmarks/mathlie_symmetries.py compare $D/mathlie-new.jsonl --jobs 3 --timeout 120 --out $D/mathlie-compare-new.jsonl > $D/mathlie-compare-new.log 2>&1
merge $D/mathlie.jsonl $D/mathlie-new.jsonl
merge $D/mathlie-compare.jsonl $D/mathlie-compare-new.jsonl
stage gap
$N uv run --quiet python benchmarks/gap_lie_algebra.py --out $D/gap.jsonl > $D/gap.log 2>&1
stage extras-detail
$N uv run --quiet --with "$G" python $D/extras_detail.py > $D/extras-detail.log 2>&1
stage solver
$N uv run --quiet python $D/solver_catalog.py $D/solver-new.jsonl "$ONLY" > $D/solver-new.log 2>&1
merge $D/solver.jsonl $D/solver-new.jsonl
stage integrate
idx=$(uv run --quiet python -c "
import sys; sys.path.insert(0, 'tests')
from symmetry_catalog import CATALOG
odes = [e for e in CATALOG if e.kind == 'ode' and e.generators]
print(' '.join(str(i) for i, e in enumerate(odes) if any(o in e.name for o in sys.argv[1].split(','))))" "$ONLY")
for i in $idx; do echo $i; done | xargs -P 3 -I{} sh -c "$N timeout 300 uv run --quiet python benchmarks/integrate_catalog.py {} || echo '{\"i\": {}, \"status\": \"timeout\"}'" > $D/integrate-new.jsonl 2> $D/integrate-new.log
merge $D/integrate.jsonl $D/integrate-new.jsonl i
stage done
