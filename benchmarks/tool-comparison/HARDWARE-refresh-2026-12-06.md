# Benchmark update after #181, 2026-12-06

- Commit: 61af27b (symengine-181), src unchanged during the run
- CPU: AMD Ryzen 9 7900X 12-Core Processor, 24 threads
- RAM: 29 GB
- OS: Linux 7.0.0-44-generic
- Python 3.14.4, SymPy 1.14.0, python-flint 0.9.0, symengine 0.15.0
- Conditions: refresh-181.sh, at most 3 processes until 11:10 (REDUCE, ReLie, DIMSYM, SPDE runs), then at most 5, nice 19, memory limits per tool; load before start: 1.31 1.26 1.20
- Afterwards: comparisons of the PDE systems and of rows with rejected generators repeated (compare only, --jobs 5), deli_janet on the whole catalogue again; 14:40-15:10
