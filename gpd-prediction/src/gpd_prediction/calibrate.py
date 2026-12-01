"""Generate calibration tables with independently scrambled Sobol spacings."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from scipy.stats import qmc
from .core import KNOTS,fit_batch,log_quantile,basis,log_sample,survival

SHAPES=np.r_[np.linspace(-.5,1,31),1.3,1.7,2.2,3,4,5.5,7.5,10,12]
VALID=np.array([-.475,-.35,-.15,.1,.35,.65,.95,1.5,2.6,4.5,9,16,25])

def draw(n,power,seed,shapes):
    u=qmc.Sobol(n,scramble=True,seed=seed).random_base2(power)
    # Ordered exponentials via independent spacings, not by sorting Sobol points.
    e=np.cumsum(-np.log(np.maximum(u[:,::-1],np.finfo(float).tiny))/np.arange(n,0,-1),axis=1)
    ranks=np.array([r for r in (1,2,3,5,8,12,20,30) if r<=n])
    cv=np.column_stack([np.exp(-e[:,-ranks])-ranks/(n+1),-e[:,-1]+np.sum(1/np.arange(1,n+1)),1-e.mean(axis=1),np.mean(np.exp(-.5*e),axis=1)-2/3,np.mean(np.exp(-e),axis=1)-.5,np.mean(np.exp(-2*e),axis=1)-1/3,np.mean(e*e,axis=1)-2])
    fits=np.array([fit_batch(log_sample(e,k)) for k in shapes])
    return fits,cv

def adjust(pcv,ps,cv):
    beta=np.linalg.lstsq(pcv-pcv.mean(axis=0),ps-ps.mean(),rcond=1e-10)[0]
    return cv@beta

def calibrate(fits,cv,pilot,pcv,shapes,alpha):
    i,v=basis(fits[:,:,0]); pi,pv=basis(pilot[:,:,0])
    q=log_quantile(fits[:,:,0],fits[:,:,1],alpha); pq=log_quantile(pilot[:,:,0],pilot[:,:,1],alpha)
    D=np.diff(np.eye(len(KNOTS)),axis=0)/np.diff(KNOTS)[:,None]; D=np.diff(D,axis=0)
    correction=np.zeros(len(shapes))
    def evaluate(h):
        res=[]; jac=[]
        for j,k in enumerate(shapes):
            s,d=survival(q[j]+(1-v[j])*h[i[j]]+v[j]*h[i[j]+1],k)
            res.append((s.mean()-correction[j])/alpha-1)
            jac.append((np.bincount(i[j],weights=d*(1-v[j]),minlength=len(h))+np.bincount(i[j]+1,weights=d*v[j],minlength=len(h)))/(len(s)*alpha))
        return np.r_[res,.001*(D@h)],np.vstack([jac,.001*D])
    def solve(start): return least_squares(lambda h:evaluate(h)[0],start,jac=lambda h:evaluate(h)[1],bounds=(-12,12),max_nfev=60).x
    h=solve(np.zeros(len(KNOTS)))
    for j,k in enumerate(shapes):
        ps,_=survival(pq[j]+(1-pv[j])*h[pi[j]]+pv[j]*h[pi[j]+1],k)
        correction[j]=adjust(pcv,ps,cv).mean()
    h=solve(h)
    return h,float(np.max(np.abs(evaluate(h)[0][:len(shapes)])))

def validate(h,alpha,shapes,draws,pilot):
    pf,pcv=pilot; pi,pv=basis(pf[:,:,0]); pq=log_quantile(pf[:,:,0],pf[:,:,1],alpha)
    vals=[]
    for fits,cv in draws:
        i,v=basis(fits[:,:,0]); q=log_quantile(fits[:,:,0],fits[:,:,1],alpha); row=[]
        for j,k in enumerate(shapes):
            ps,_=survival(pq[j]+(1-pv[j])*h[pi[j]]+pv[j]*h[pi[j]+1],k)
            s,_=survival(q[j]+(1-v[j])*h[i[j]]+v[j]*h[i[j]+1],k)
            row.append((s-adjust(pcv,ps,cv)).mean()/alpha)
        vals.append(row)
    a=np.array(vals); return a.mean(axis=0),a.std(axis=0,ddof=1)/np.sqrt(len(a))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--n',type=int,nargs='+',default=[20,30,40,50,60,75,100,125,150,200,250,300,400,500,750,1000])
    p.add_argument('--alpha',type=float,nargs='+',default=[.2,.15,.1,.075,.05,.025,.02,.01,.0075,.005,.003,.002,.001,.0005])
    p.add_argument('--power',type=int,default=14); p.add_argument('--replicates',type=int,default=8)
    p.add_argument('--output',type=Path,required=True); p.add_argument('--seed',type=int,default=90210)
    args=p.parse_args()
    if args.replicates<2: p.error('At least two replicates required')
    table=dict(version=1,knots=KNOTS.tolist(),calibration_shapes=SHAPES.tolist(),validation_shapes=VALID.tolist(),power=args.power,replicates=args.replicates,seed=args.seed,rows=[])
    for n in args.n:
        pilot,pcv=draw(n,args.power,args.seed+100000*n,SHAPES)
        blocks=[draw(n,args.power,args.seed+100000*n+r+1,SHAPES) for r in range(args.replicates)]
        fits=np.concatenate([b[0] for b in blocks],axis=1); cv=np.concatenate([b[1] for b in blocks])
        vp=draw(n,args.power,args.seed+100000*n+50000,VALID)
        vd=[draw(n,args.power,args.seed+100000*n+50001+r,VALID) for r in range(args.replicates)]
        for a in args.alpha:
            h,err=calibrate(fits,cv,pilot,pcv,SHAPES,a); v,se=validate(h,a,VALID,vd,vp)
            table['rows'].append(dict(n=n,alpha=a,log_factors=h.tolist(),calibration_error=err,validation_ratio=v.tolist(),validation_se=se.tolist(),accepted=bool(err<=.005 and np.max(np.abs(v-1)+2*se)<=.01)))
        args.output.write_text(json.dumps(table,indent=1)+'\n'); print('completed',n,flush=True)

if __name__=='__main__': main()
