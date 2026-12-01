# Generalised Pareto prediction intervals

Numerically calibrated one-sided frequentist prediction bounds for a future iid GPD observation with known threshold and unknown shape and scale. This research implementation reconstructs the scaled plug-in method described in the 1 December 2026 research summary. It is not an exact-coverage theorem or a confidence interval for a population quantile.

## Installation and use

```bash
pip install 'git+https://github.com/ProteusLLP/proteus-research.git@gpd-prediction-package#subdirectory=gpd-prediction'
```

```python
from gpd_prediction import upper_bound, log_factor, fit, available_grid
import numpy as np

sample = np.random.default_rng(42).exponential(size=100)
u = upper_bound(sample, coverage=0.995)
xi, sigma = fit(sample)
c = np.exp(log_factor(len(sample), 0.005, xi))
```

For raw observations above a fixed known threshold, pass `threshold=...`; `return_log=True` returns the log of the exceedance bound. The sample must contain strictly positive, finite exceedances and not be constant. All observations contribute to the constrained likelihood (shape >= -1). The uniform boundary and exponential limit are compared with the profile-likelihood candidates. The numerical scan is not a proof of global optimisation.

## Table and scope

The package bundles a plain CSV (`src/gpd_prediction/factors.csv`) of 154 rows: sample sizes 30, 40, 50, 60, 75, 100, 125, 150, 200, 250 and 750; coverage 80%, 85%, 90%, 92.5%, 95%, 97.5%, 98%, 99%, 99.25%, 99.5%, 99.7%, 99.8%, 99.9% and 99.95%. Each row records the integration budget, calibration error, maximum independent validation error, maximum of absolute relative validation error plus twice the estimated standard error, acceptance flag, and log factors h0 through h22 at the knots in `core.KNOTS`.

Interpolation is linear in reciprocal n, log(alpha) and fitted shape (with the final fitted-shape slope continued above the last knot). No extrapolation in n or alpha is permitted. All corners must be accepted by default. `allow_unvalidated=True` permits exploratory use of provisional corners; this does not improve their coverage. An accepted row has maximum relative calibration error <=0.005 and maximum over the independent validation grid of |estimated noncoverage / alpha - 1| + 2 estimated SE <=0.01. This is a numerical screening rule, not a simultaneous confidence bound or coverage guarantee. Interpolated points have no guarantee from the corners alone.

Calibration shapes span -0.5 to 12, validation shapes span -0.475 to 25. The continued slope is empirically fitted, not an analytical guarantee at infinity. Shape outside the investigated true-shape range, highly discrete/censored samples, unknown threshold, or dependent observations are outside scope. Some cells, especially small n and very high coverage, are provisional; the default refuses them. A denser or more precise run may improve their status.

The n=100 rows use 4 independent scrambles of 8192 points per calibration shape and another 4 for validation, plus separate pilots for control coefficients. Other rows use 4 x 1024 points per shape and are pilot-resolution. At n=100 and coverage 99.5%, maximum independent relative noncoverage error is 0.001955, maximum SE 0.001080, and c(0) = 1.16465. At n=750 and coverage 99.95%, maximum observed relative error is 0.003957 (pilot resolution). The screening accepted 107 of 154 rows.

## Reproduce or extend

From the package directory after `pip install -e .`:

```bash
python -m gpd_prediction.calibrate --n 100 --power 13 --replicates 4 --output high_precision.json
python -m gpd_prediction.calibrate --n 30 40 50 60 75 125 150 200 250 750 --power 10 --replicates 4 --output expanded.json
python make_csv.py factors.csv expanded.json high_precision.json
```

The default seed is 90210. The default alpha grid matches the bundled table. To use a separately generated CSV, pass `table_path='factors.csv'` to `log_factor` or `upper_bound`. Larger runs can use `--power 14 --replicates 8` or higher; the command also supports arbitrary n and alpha grids. Calibration cost is dominated by full-sample profile fitting and can be reduced by setting `NUMBA_NUM_THREADS` and `OPENBLAS_NUM_THREADS` appropriately. The JSON output preserves shape-by-shape validation estimates and replicate standard errors. The shipped CSV rounds log factors to six decimal places.

Run `pip install -e '.[test]'` followed by `pytest -q` for the unit tests. The package uses SciPy Sobol directly, with independent scrambles and order-statistic spacings, to avoid requiring PAL.
