"""Independent check of simultaneous n and alpha interpolation."""
import json
import numpy as np
from gpd_prediction import log_factor
from gpd_prediction.core import KNOTS
from gpd_prediction.calibrate import draw,validate,VALID
cases=[(110,.008),(175,.008),(500,.006)]
results=[]
for n,a in cases:
    h=np.array([log_factor(n,a,k) for k in KNOTS]); seed=31670000+n*100
    pilot=draw(n,11,seed,VALID)
    draws=[draw(n,11,seed+r+1,VALID) for r in range(4)]
    v,se=validate(h,a,VALID,draws,pilot)
    results.append(dict(n=n,alpha=a,shapes=VALID.tolist(),ratio=v.tolist(),se=se.tolist()))
    print(json.dumps(results),flush=True)
