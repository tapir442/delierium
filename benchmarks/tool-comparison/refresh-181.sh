#!/bin/bash
# Benchmark update after #181 (2026-12-06), symengine-181: all tools on the 311 entries added
# since 2.7.5 (add-entries.sh, names in only-181.txt), then delierium's side on the whole
# catalogue (Janet bases and generators, BLAD, solver, integrate_ode, CoCoA, Weyl) for its times.
# The other tools' runs on the older entries do not depend on delierium. <= 5 processes, nice 19.
cd /home/tapir/research-disk/delierium
D=benchmarks/tool-comparison
export WOLFRAMSCRIPT_KERNELPATH=/opt/Wolfram/WolframKernel LC_ALL=C
stage() { echo "STAGE $1 $(date +%H:%M:%S)" >> $D/stages-181.log; }
N="nice -n 19"
stage add-entries
sed "s/stages-add.log/stages-181.log/" $D/add-entries.sh > $D/.add-181.sh
bash $D/.add-181.sh "$(cat $D/only-181.txt)"
rm -f $D/.add-181.sh
stage deli-catalog
$N uv run --quiet python benchmarks/sympy_symmetries.py run --out $D/deli-catalog-181.jsonl --jobs 5 --timeout 60 --suites catalog --tools deli_janet,deli_gens > $D/deli-catalog-181.log 2>&1
python3 - $D/sympy-catalog.jsonl $D/deli-catalog-181.jsonl <<'PY'
import json, sys
file, new = sys.argv[1:]
rows = lambda f: [json.loads(l) for l in open(f) if l.strip()]
add = [r for r in rows(new) if r.get("suite") != "meta"]
keys = {(r.get("name"), r.get("tool")) for r in add}
keep = [r for r in rows(file) if (r.get("name"), r.get("tool")) not in keys]
open(file, "w").writelines(json.dumps(r, default=str) + "\n" for r in keep + add)
print(file, len(keep), "+", len(add))
PY
stage blad
mv $D/blad.partial $D/blad.partial-before-181  # a rerun skips the names in .partial
$N env PYTHONPATH=. uv run --quiet --with DifferentialAlgebra python benchmarks/blad_crosscheck.py --workers 5 --timeout 300 --out $D/blad > $D/blad.log 2>&1
stage solver
$N uv run --quiet python $D/solver_catalog.py $D/solver.jsonl > $D/solver.log 2>&1
stage integrate
n=$(uv run --quiet python -c "import sys; sys.path.insert(0, 'tests'); from symmetry_catalog import CATALOG; print(sum(e.kind == 'ode' and bool(e.generators) for e in CATALOG))")
seq 0 $((n - 1)) | xargs -P 5 -I{} sh -c "$N timeout 300 uv run --quiet python benchmarks/integrate_catalog.py {} || echo '{\"i\": {}, \"status\": \"timeout\"}'" > $D/integrate.jsonl 2> $D/integrate.log
stage cocoa
$N uv run --quiet python benchmarks/cocoa_janet.py --out $D/cocoa.jsonl > $D/cocoa.log 2>&1
stage weyl
$N uv run --quiet python benchmarks/weyl_janet.py --n 200 --out $D/weyl.jsonl > $D/weyl.log 2>&1
stage done
# Afterwards (same day, src unchanged): the comparisons of the 185 PDE systems and of the rows with
# rejected generators repeated with `reduce_symmetries.py compare` / `mathlie_symmetries.py compare`
# (--jobs 5) after catalog_helpers.py and the checker learned PDE systems (verify_symmetry), and
# deli_janet run again on the whole catalogue (`sympy_symmetries.py run --tools deli_janet`).
