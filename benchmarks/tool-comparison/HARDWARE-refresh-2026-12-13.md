# Full refresh, 2026-12-13

- Commit: debe307 (main), worktree with its own venv, src unchanged during the run
- CPU: AMD Ryzen 9 7900X 12-Core Processor, 24 threads
- RAM: 29 GB
- OS: Linux 7.0.0-48-generic
- Python 3.14.7, SymPy 1.14.0, python-flint 0.9.0, symengine 0.15.0
- Conditions: refresh-1.sh, one process (--jobs/--workers/xargs -P 1, symmgrp and Weyl thread pools 1 instead of 8), nice 19, systemd unit CPUQuota=100%, MemoryMax=16G, memory limits per tool; load before start: 0.33 0.56 0.67
- Start 2026-12-13 22:02, main pass done 2026-12-15 16:09; load about 1 throughout
- symmgrp, ReLie and DIMSYM failed in the main pass (their packages are not in git and were missing in the worktree): run again 2026-12-15 16:10-23:25 (symlinks to the local installations)
- solver and integrate read the catalogue and src of another checkout (hard-coded path, fixed in solver_catalog.py and integrate_catalog.py): run again 2026-12-15 23:26 - 2026-12-16 07:09; integrate output filtered to JSON lines (FLINT out-of-memory messages went to stdout)
