"""Compare RQMC with and without controls against matched-size pseudo-MC."""
import json
import numpy as np
from gpd_prediction.calibrate import draw,adjust
from gpd_prediction.core import fit_batch,log_sample,log_quantile,basis,survival,KNOTS
from gpd_prediction import log_factor

n=100; alpha=.005; shapes=np.array([-.35,.35,1.,5.,25.]); power=11; reps=8
h=np.array([log_factor(n,alpha,x) for x in KNOTS])
def vals(fits):
    out=[]
    for j,k in enumerate(shapes):
        f=fits[j]; i,v=basis(f[:,0]); out.append(survival(log_quantile(f[:,0],f[:,1],alpha)+(1-v)*h[i]+v*h[i+1],k)[0])
    return np.array(out)
pf,pcv=draw(n,power,718001,shapes); ps=vals(pf)
rq=[]; rqcv=[]; mc=[]
for r in range(reps):
    f,cv=draw(n,power,718010+r,shapes); s=vals(f)
    rq.append(s.mean(axis=1)/alpha)
    rqcv.append([(s[j]-adjust(pcv,ps[j],cv)).mean()/alpha for j in range(len(shapes))])
    rng=np.random.default_rng(719010+r); e=np.sort(rng.exponential(size=(2**power,n)),axis=1)
    f=np.array([fit_batch(log_sample(e,k)) for k in shapes]); mc.append(vals(f).mean(axis=1)/alpha)
res=dict(shapes=shapes.tolist(),power=power,replicates=reps,seed=718001,ratio_se={name:(np.std(a,axis=0,ddof=1)/np.sqrt(reps)).tolist() for name,a in [('mc',mc),('rqmc',rq),('rqmc_cv',rqcv)]})
print(json.dumps(res,indent=2))
