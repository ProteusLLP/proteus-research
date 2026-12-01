"""Tabulated, near-exact frequentist upper prediction bounds for the GEV."""
from importlib.resources import files
from functools import lru_cache
from decimal import Decimal
from pathlib import Path
import json
import numpy as np
from .core import KNOTS, fit, g_quantile, basis

@lru_cache(maxsize=4)
def _table(table_path=None):
    path=files(__package__).joinpath('factors.json') if table_path is None else Path(table_path)
    data=json.loads(path.read_text(encoding='utf-8'))
    if data['version']!=1 or not np.array_equal(data['knots'],KNOTS): raise ValueError('Incompatible table')
    return {(r['n'],r['alpha']):r for r in data['rows']}

def available_grid(*,table_path=None):
    """Return diagnostics and factors for each tabulated pair."""
    import copy
    return copy.deepcopy(list(_table(table_path).values()))

def _bracket(grid,x):
    grid=np.array(sorted(set(grid)))
    if x<grid[0] or x>grid[-1]: raise ValueError('Outside tabulated range; calibrate directly')
    j=np.searchsorted(grid,x)
    if j<len(grid) and grid[j]==x: return [(grid[j],1.)]
    return [(grid[j-1],(grid[j]-x)/(grid[j]-grid[j-1])),(grid[j],(x-grid[j-1])/(grid[j]-grid[j-1]))]

def log_factor(n,alpha,shape,*,allow_unvalidated=False,table_path=None):
    """Interpolate log correction in reciprocal n, log alpha and fitted xi.

    Refuses provisional corners unless allow_unvalidated is set. Corner
    validation is not validation of the interpolated point.
    """
    if not np.isfinite(n) or int(n)!=n or n<5 or not 0<alpha<.5 or not np.isfinite(shape) or not -.9<=shape<=5: raise ValueError('Invalid sample size, alpha or fitted shape')
    table=_table(table_path); ns={n0 for n0,a in table}; aa={a for n0,a in table}
    h=np.zeros(len(KNOTS))
    for x,w in _bracket([1/n0 for n0 in ns],1/n):
        for y,v in _bracket([np.log(a) for a in aa],np.log(alpha)):
            key=(min(ns,key=lambda a:abs(1/a-x)),min(aa,key=lambda a:abs(np.log(a)-y)))
            r=table.get(key)
            if r is None: raise ValueError(f'Missing table corner {key}')
            if not r['accepted'] and not allow_unvalidated: raise ValueError(f'Provisional table corner {key}; use allow_unvalidated=True only for research')
            h+=w*v*np.asarray(r['log_factors'])
    i,v=basis(shape); return float((1-v)*h[i]+v*h[i+1])

def upper_bound(sample,coverage=.995,*,allow_unvalidated=False,table_path=None):
    """Predict one future iid GEV observation with all three parameters unknown."""
    if not np.isfinite(coverage) or not .5<coverage<1: raise ValueError('Coverage must lie in (.5,1)')
    alpha=float(Decimal(1)-Decimal(str(coverage))); k,m,s=fit(sample)
    return float(m+s*g_quantile(k,alpha)*np.exp(log_factor(len(sample),alpha,k,allow_unvalidated=allow_unvalidated,table_path=table_path)))

__all__=['fit','upper_bound','log_factor','available_grid']
