"""Independent off-grid validation of interpolation at n=125, coverage 99.25%."""
import numpy as np
from gev_prediction import log_factor
from gev_prediction.core import KNOTS
from gev_prediction.calibrate import draw,validate,VALID

if __name__=='__main__':
    n,a=125,.0075
    h=np.array([log_factor(n,a,k) for k in KNOTS])
    pilot=draw(n,10,713300,VALID)
    draws=[draw(n,10,713301+r,VALID) for r in range(4)]
    v,se,_=validate(h,a,draws,pilot)
    print('shape,noncoverage_ratio,se')
    for k,r,s in zip(VALID,v,se): print(f'{k},{r:.7f},{s:.7f}')
    print('maximum observed relative error:',max(abs(v-1)))
    print('maximum relative error plus twice SE:',max(abs(v-1)+2*se))
