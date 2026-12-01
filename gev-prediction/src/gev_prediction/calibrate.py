"""Calibrate and independently validate GEV prediction factors with Sobol RQMC."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.stats import qmc
from scipy.optimize import least_squares
from .core import KNOTS,fit_batch,g_quantile,sample_from_gumbel,basis,survival

SHAPES=np.array([-.5,-.4,-.3,-.2,-.1,0,.1,.2,.3,.4,.5,.65,.8,1.,1.25,1.5,2.])
VALID=np.array([-.475,-.35,-.15,.05,.25,.45,.725,.9,1.125,1.4,1.8,2.])

def draw(n,power,seed,shapes):
    u=qmc.Sobol(n,scramble=True,seed=seed).random_base2(power)
    e=np.cumsum(-np.log(np.maximum(u[:,::-1],np.finfo(float).tiny))/np.arange(n,0,-1),axis=1)
    g=-np.log(e[:,::-1]); ranks=np.array([r for r in (1,2,3,5,8,12,20) if r<=n])
    # Exact uniform order statistic and exponential moment expectations.
    cv=np.column_stack([np.exp(-e[:,-ranks])-ranks/(n+1), np.exp(-e[:,ranks-1])-(n+1-ranks)/(n+1),1-e.mean(axis=1),np.mean(np.exp(-.5*e),axis=1)-2/3,np.mean(e*e,axis=1)-2])
    return np.array([fit_batch(sample_from_gumbel(g,k)) for k in shapes]),cv

def correction(pcv,ps,cv):
    beta=np.linalg.lstsq(pcv-pcv.mean(0),ps-ps.mean(),rcond=1e-10)[0]
    return cv@beta

def prepare(fits,alpha):
    i,v=basis(fits[:,:,0]); q=fits[:,:,2]*g_quantile(fits[:,:,0],alpha)
    return i,v,fits[:,:,1],q

def eval_shape(prep,h,j,k):
    i,v,m,q=(a[j] for a in prep); delta=q*np.exp((1-v)*h[i]+v*h[i+1]); s,d=survival(m+delta,k)
    return s,d*delta

def calibrate(fits,cv,pilot,pcv,alpha):
    p=prepare(fits,alpha); pp=prepare(pilot,alpha); D=np.diff(np.diff(np.eye(len(KNOTS)),axis=0)/np.diff(KNOTS)[:,None],axis=0)
    corr=np.zeros(len(SHAPES))
    def evaluate(h):
        res=[]; jac=[]
        for j,k in enumerate(SHAPES):
            s,d=eval_shape(p,h,j,k); i,v=p[0][j],p[1][j]
            res.append((s.mean()-corr[j])/alpha-1)
            jac.append((np.bincount(i,weights=d*(1-v),minlength=len(h))+np.bincount(i+1,weights=d*v,minlength=len(h)))/(len(s)*alpha))
        return np.r_[res,.003*(D@h)],np.vstack([jac,.003*D])
    def solve(h): return least_squares(lambda h:evaluate(h)[0],h,jac=lambda h:evaluate(h)[1],bounds=(-8,8),max_nfev=100).x
    h=solve(np.zeros(len(KNOTS)))
    for j,k in enumerate(SHAPES): corr[j]=correction(pcv,eval_shape(pp,h,j,k)[0],cv).mean()
    h=solve(h)
    return h,float(np.max(abs(evaluate(h)[0][:len(SHAPES)])))

def validate(h,alpha,draws,pilot):
    pf,pcv=pilot; pp=prepare(pf,alpha); vals=[]; base=[]
    for fits,cv in draws:
        p=prepare(fits,alpha); row=[]; raw=[]
        for j,k in enumerate(VALID):
            ps,_=eval_shape(pp,h,j,k); s,_=eval_shape(p,h,j,k)
            row.append((s-correction(pcv,ps,cv)).mean()/alpha)
            ps,_=eval_shape(pp,np.zeros(len(h)),j,k); s,_=eval_shape(p,np.zeros(len(h)),j,k)
            raw.append((s-correction(pcv,ps,cv)).mean()/alpha)
        vals.append(row); base.append(raw)
    a=np.array(vals); return a.mean(0),a.std(0,ddof=1)/np.sqrt(len(a)),np.mean(base,0)

def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--n',type=int,nargs='+',default=[30,50,100,200,500]); p.add_argument('--alpha',type=float,nargs='+',default=[.1,.05,.025,.01,.005,.001]); p.add_argument('--power',type=int,default=10); p.add_argument('--replicates',type=int,default=4); p.add_argument('--output',type=Path,required=True); p.add_argument('--seed',type=int,default=49261); args=p.parse_args()
    if args.replicates<2 or any(n<5 for n in args.n) or any(not 0<a<.5 for a in args.alpha): p.error('Need n>=5, alpha in (0,.5), and >=2 replicates')
    table=dict(version=1,knots=KNOTS.tolist(),calibration_shapes=SHAPES.tolist(),validation_shapes=VALID.tolist(),power=args.power,replicates=args.replicates,seed=args.seed,rows=[])
    for n in args.n:
        seed=args.seed+100000*n
        pilot,pcv=draw(n,args.power,seed,SHAPES)
        blocks=[draw(n,args.power,seed+r+1,SHAPES) for r in range(args.replicates)]
        fits=np.concatenate([b[0] for b in blocks],axis=1); cv=np.concatenate([b[1] for b in blocks])
        vp=draw(n,args.power,seed+50000,VALID); vd=[draw(n,args.power,seed+50001+r,VALID) for r in range(args.replicates)]
        for a in args.alpha:
            h,err=calibrate(fits,cv,pilot,pcv,a); v,se,raw=validate(h,a,vd,vp)
            table['rows'].append(dict(n=n,alpha=a,log_factors=h.tolist(),calibration_error=err,validation_ratio=v.tolist(),validation_se=se.tolist(),uncalibrated_ratio=raw.tolist(),accepted=bool(err<=.01 and np.max(abs(v-1)+2*se)<=.03)))
        args.output.write_text(json.dumps(table,indent=1)+'\n'); print('completed',n,flush=True)

if __name__=='__main__': main()
