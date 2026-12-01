"""Numerically calibrated upper prediction bounds for the known-threshold GPD."""
from importlib.resources import files
from functools import lru_cache
import csv
import numpy as np
from .core import KNOTS,fit,log_quantile,basis,fit_log

@lru_cache(maxsize=1)
def _table():
    with files(__package__).joinpath('factors.csv').open('r',encoding='utf-8') as f:
        rows=list(csv.DictReader(f))
    return {(int(r['n']),float(r['alpha'])):r for r in rows}

def available_grid():
    """Return all tabulated pairs and their validation diagnostics (copies)."""
    return [dict(r) for r in _table().values()]

def _bracket(grid,x):
    grid=np.array(sorted(set(grid)))
    if x<grid[0] or x>grid[-1]: raise ValueError('Outside tabulated range; calibrate directly')
    j=np.searchsorted(grid,x)
    if j<len(grid) and grid[j]==x: return [(grid[j],1.)]
    return [(grid[j-1],(grid[j]-x)/(grid[j]-grid[j-1])),(grid[j],(x-grid[j-1])/(grid[j]-grid[j-1]))]

def log_factor(n,alpha,shape,*,allow_unvalidated=False):
    """Interpolate log c in reciprocal n, log alpha and estimated shape.

    Reject extrapolation in n and alpha, and provisional rows by default.
    Validation of corners does not establish coverage at interpolated points.
    """
    if not np.isfinite(n) or int(n)!=n or n<2 or not 0<alpha<1 or not np.isfinite(shape) or shape<-1:
        raise ValueError('Invalid n, alpha or fitted shape')
    table=_table(); ns={n0 for n0,a in table}; alphas={a for n0,a in table}
    nw=_bracket([1/n0 for n0 in ns],1/n); aw=_bracket([np.log(a) for a in alphas],np.log(alpha))
    h=np.zeros(len(KNOTS))
    for x,w in nw:
        for y,v in aw:
            key=(min(ns,key=lambda a:abs(1/a-x)),min(alphas,key=lambda a:abs(np.log(a)-y)))
            r=table.get(key)
            if r is None: raise ValueError(f'Missing table corner {key}; calibrate directly')
            if r['accepted']!='1' and not allow_unvalidated: raise ValueError(f'Provisional table corner {key}; use allow_unvalidated=True only for research')
            h+=w*v*np.array([float(r[f'h{i}']) for i in range(len(KNOTS))])
    i,v=basis(shape)
    return float((1-v)*h[i]+v*h[i+1])

def upper_bound(sample,coverage=.995,*,threshold=0.,allow_unvalidated=False,return_log=False):
    """One-sided prediction bound, not a confidence bound for a quantile.

    Input observations are raw losses above a fixed known threshold. With
    return_log=True return log of the bound above threshold (not log raw loss).
    """
    if not np.isfinite(threshold): raise ValueError('Nonfinite threshold')
    x=np.asarray(sample,dtype=float)-threshold
    if x.ndim!=1 or len(x)<2 or not np.all(np.isfinite(x)) or np.any(x<=0) or np.ptp(x)==0:
        raise ValueError('Need positive finite nonconstant exceedances')
    alpha=float(format(1-coverage,'.15g'))
    k,ls=fit_log(np.sort(np.log(x)))
    u=float(log_quantile(k,ls,alpha)+log_factor(len(x),alpha,k,allow_unvalidated=allow_unvalidated))
    if return_log: return u
    if u>np.log(np.finfo(float).max): raise OverflowError('Use return_log=True')
    result=threshold+np.exp(u)
    if not np.isfinite(result): raise OverflowError('Use return_log=True')
    return float(result)

__all__=['fit','upper_bound','log_factor','available_grid']
