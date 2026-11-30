# New catalogue entries, 2026-11-29 (add-entries.sh), second batch

The 52 entries of the group MDPI_SYMMETRY (articles of the journal Symmetry and related
preprints) run through the catalogue stages of refresh.sh and merged into the result files
by name; the other entries keep their results (HARDWARE-refresh-2026-11-27.md,
HARDWARE-add-2026-11-29.md).

- CPU: AMD Ryzen 9 7900X 12-Core Processor, 24 threads; RAM: 29 GiB
- OS: Linux 7.0.0-44-generic
- Python 3.14.4, SymPy 1.14.0, delierium 2.7.4 (bd9d65c; src unchanged since the refresh, 6b2eaf8)
- sympy-extras 0.0.2 (SymPy tools) and git fbca643a (extras tools); REDUCE, Maxima, GAP, Wolfram kernel as in the refresh
- run: nice 19, at most 3 processes, per-task limits as in the scripts; idle machine (load 0.18 before start, 13:29)
- GAP and extras-detail rerun on the whole catalogue (they are quick)
