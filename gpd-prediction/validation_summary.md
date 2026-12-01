# Independent numerical checks

## Variance reduction

n=100, alpha=0.005; eight replicates of 2048 training samples per shape, with conditional survival integrated out in every method. The controls use an additional independent pilot of 2048 samples. Standard errors are for noncoverage divided by alpha. Results in benchmark_results.json.

| True shape | MC | RQMC | RQMC with controls |
|---:|---:|---:|---:|
| -0.35 | 0.006802 | 0.002073 | 0.000795 |
| 0.35 | 0.005489 | 0.002491 | 0.001504 |
| 1 | 0.004500 | 0.001530 | 0.001086 |
| 5 | 0.002598 | 0.000595 | 0.000645 |
| 25 | 0.003007 | 0.000470 | 0.000287 |

This is a finite benchmark, not a claim of uniform variance reduction. At shape 5 the additional controls slightly increased the estimated RQMC standard error.

## Interpolation

Four independent scrambles of 2048 samples per true shape with a separate pilot. Both n and alpha were off-grid; final CSV used.

| n | alpha | Maximum absolute relative noncoverage error | Maximum replicate SE |
|---:|---:|---:|---:|
| 110 | 0.008 | 0.00334309 | 0.00144594 |
| 175 | 0.008 | 0.00287840 | 0.00065133 |
| 500 | 0.006 | 0.00245992 | 0.00088317 |

## Scope

16 unit tests passed locally, and an installable wheel was built. Calibration uses 40 true shapes and validation uses 13 separate true shapes (including extrapolation to 16 and 25). No proof of exact coverage or global optimisation is asserted. Only 107 of the 154 table rows meet the numerical screening criterion; remaining rows are provisional. The n=100 rows use 32768 samples per shape, while other rows use 4096. Larger replication budgets are particularly important for small samples, high coverage and the negative-shape region.
