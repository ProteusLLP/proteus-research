# GEV prediction bounds

Numerical frequentist calibration of a one-sided upper prediction bound for one future iid GEV observation with unknown location, scale and shape. Not an exact coverage theorem or a confidence interval for a population return level.

## Installation

```bash
pip install 'git+https://github.com/ProteusLLP/proteus-research.git@gev-prediction-package#subdirectory=gev-prediction'
```

```python
import numpy as np
from gev_prediction import fit, upper_bound, log_factor, available_grid

x = np.random.default_rng(42).gumbel(size=100)
u = upper_bound(x, coverage=0.995)
xi, mu, sigma = fit(x)
c = np.exp(log_factor(len(x), 0.005, xi))
```

The shape convention is positive for a heavy tail, opposite to scipy.stats.genextreme.c.
Write L = -log(-log(1-alpha)), and g(xi) = expm1(xi*L)/xi, with limit L at zero.
The bound is mu_hat + sigma_hat * g(xi_hat) * c(n,alpha,xi_hat).
This scales the distance from the fitted location, not the raw quantile, so it is equivariant under positive affine transformations. For negative shapes it can exceed the fitted endpoint, and it need not exceed the sample maximum.

The numerical estimator uses all observations in a constrained GEV likelihood optimisation, with fitted shape between -0.9 and 5. The bounds avoid the unbounded likelihood regime and extreme numerical fits. This is a deterministic numerical estimator, not a proof of a global maximum. Do not substitute arbitrary estimates from a different fitter without recalibrating.

## Tabulated factors

48 cells: sample sizes 30, 50, 75, 100, 150, 200, 300, 500 and coverage 90%, 95%, 97.5%, 99%, 99.5%, 99.9%. The true calibration shapes run from -0.5 to 2. Independent validation is on 12 shapes from -0.475 to 2 (2 also a calibration shape, but independent draws).

Log factors are linearly interpolated in 1/n, log(alpha), and fitted shape, with constant fitted-shape tails. No extrapolation in n or alpha is supported. Coverage outside the tested true-shape range is unknown.
Each grid cell carries the integration budget, maximum relative calibration and independent validation errors, maximum validation SE, maximum absolute relative validation error plus two numerical SEs, unadjusted plug-in error, and acceptance flag.
41 of 48 cells pass the screening rule (calibration error <=1% and validation error plus 2 SE <=3% of nominal noncoverage). This is a pragmatic numerical screening rule, not a simultaneous confidence guarantee. Provisional corners are refused by default; allow_unvalidated=True opts into their use for research. Interpolated points have not been comprehensively validated.
At n=100 and coverage 99.5%, observed maximum relative noncoverage error is 0.1664% compared with 111.34% for the plug-in estimator; maximum numerical SE is 0.1276%.

## Reproduction

Use Python 3.10 or newer and install with pip install -e '.[test]'. Run pytest -q.
The package uses SciPy scrambled Sobol, ordered exponential spacings, analytic integration of the future observation, common random numbers, independent pilots for control variates, and independent scrambled replicates for SE estimation.
For the bundled table:

```bash
python -m gev_prediction.calibrate --n 100 --power 11 --replicates 4 --output high.json
python -m gev_prediction.calibrate --n 30 50 75 150 200 300 500 --power 9 --replicates 4 --output expanded.json
python combine_tables.py src/gev_prediction/factors.json expanded.json high.json
python validate_interpolation.py
```

Set NUMBA_NUM_THREADS and OPENBLAS_NUM_THREADS to suit your machine. The default seed is 49261.
The n=100 cells use 8192 calibration draws per true shape and another 8192 independent validation draws, plus independent pilots. Other cells use 2048 draws per shape for each stage. The original JSON runs record shape-by-shape results; the compact table records maximum diagnostics and log factors rounded to six decimals. More precise runs can use higher --power and more --replicates; the CLI supports additional n and alpha values. Pass table_path to upper_bound, log_factor, or available_grid to use a replacement table.

The method assumes independent, identically distributed maxima from the stated GEV model. It is not calibrated for dependence, nonstationarity, discrete or censored observations, or uncertainty about the underlying distribution.
