# New catalogue entries, 2026-11-29 (add-entries.sh)

The 21 entries from Cherniha (ed.), Lie and non-Lie Symmetries (Nucci, Abd-el-Malek, Broadbridge),
run through the catalogue stages of refresh.sh and merged into the result files by name;
the other 971 entries keep their results of the 2026-11-28 refresh (HARDWARE-refresh-2026-11-27.md).

- CPU: AMD Ryzen 9 7900X 12-Core Processor, 24 threads; RAM: 29 GiB
- OS: Linux 7.0.0-44-generic
- Python 3.14.4, SymPy 1.14.0, delierium 2.7.3 (ac593a5; src unchanged since the refresh, 6b2eaf8)
- sympy-extras 0.0.2 (SymPy tools) and git fbca643a (extras tools); REDUCE, Maxima, GAP, Wolfram kernel as in the refresh
- run: nice 19, at most 3 processes, per-task limits as in the scripts; idle machine (load 0.31 before start, 09:45)
- GAP and extras-detail rerun on the whole catalogue (they are quick)
