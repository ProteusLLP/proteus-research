"""Scale-equivariant GPD prediction with a constrained profile MLE."""
import numpy as np
from numba import njit, prange

KNOTS=np.array([-1,-.8,-.65,-.5,-.4,-.3,-.2,-.1,0,.2,.4,.6,.8,1,1.3,1.7,2.2,3,4,5.5,7.5,10,13])

@njit(cache=True)
def profile(z,r,lr):
    if abs(z)<1e-7: return -np.log(np.mean(r))-1.,0.
    s=0.
    if z<0:
        t=np.expm1(z)
        for j in range(len(r)-1): s+=np.log1p(t*r[j])
        s+=z
        lt=np.log(-t)
    else:
        lt=z+np.log(-np.expm1(-z))
        for j in range(len(r)):
            v=lt+lr[j]; s+=max(v,0.)+np.log1p(np.exp(-abs(v)))
    k=s/len(r)
    if k<-1 or k==0: return -np.inf,k
    return lt-np.log(abs(k))-k-1.,k

@njit(cache=True)
def fit_log(logx,step=.5):
    m=logx[-1]; lr=logx-m; r=np.exp(lr)
    best,k,ls=0.,-1.,m
    e=-np.log(np.mean(r))-1.
    if e>best: best,k,ls=e,0.,m+np.log(np.mean(r))
    hi=max(12.,-1.25*lr[0]+10.)
    z0,f0=-8.,-np.inf; z1=z0+step; f1,_=profile(z1,r,lr)
    while z1<hi:
        z2=z1+max(step, .08*z1 if z1>12 else step); f2,_=profile(z2,r,lr)
        if f1>=f0 and f1>=f2 and np.isfinite(f1):
            a,b=z0,z2
            p=a+(b-a)*.38196601125; q=b-(b-a)*.38196601125
            fp,_=profile(p,r,lr); fq,_=profile(q,r,lr)
            for _ in range(32):
                if fp<fq:
                    a=p; p=q; fp=fq; q=b-(b-a)*.38196601125; fq,_=profile(q,r,lr)
                else:
                    b=q; q=p; fq=fp; p=a+(b-a)*.38196601125; fp,_=profile(p,r,lr)
            z=(a+b)/2; f,kk=profile(z,r,lr)
            if f>best and kk!=0:
                best,k=f,kk
                lt=z+np.log(-np.expm1(-z)) if z>0 else np.log(-np.expm1(z))
                ls=m+np.log(abs(k))-lt
        z0,f0,z1,f1=z1,f1,z2,f2
    return k,ls

@njit(cache=True,parallel=True)
def fit_batch(logx,step=.5):
    """Fit rows of sorted log-exceedances; return shape and log-scale."""
    out=np.empty((len(logx),2))
    for i in prange(len(logx)): out[i,0],out[i,1]=fit_log(logx[i],step)
    return out

def fit(sample):
    """Return shape and scale from positive finite nonconstant exceedances."""
    x=np.asarray(sample,dtype=float)
    if x.ndim!=1 or len(x)<2 or not np.all(np.isfinite(x)) or np.any(x<=0) or np.ptp(x)==0:
        raise ValueError('Need positive finite nonconstant exceedances')
    k,ls=fit_log(np.sort(np.log(x)))
    return float(k),float(np.exp(ls))

def log_quantile(k,ls,alpha):
    """Log fitted GPD upper quantile with stable exponential limit."""
    L=-np.log(alpha); k=np.asarray(k); z=k*L
    with np.errstate(divide='ignore',invalid='ignore',over='ignore'):
        v=np.where(z>30,z+np.log(-np.expm1(-z)),np.log(np.abs(np.expm1(np.minimum(z,30)))))-np.log(np.abs(k))
    return ls+np.where(np.abs(z)<1e-8,np.log(L)+z/2,v)

def basis(k):
    """Linear interpolation in fitted shape, continuing the final slope."""
    i=np.clip(np.searchsorted(KNOTS,k,side='right')-1,0,len(KNOTS)-2)
    v=(k-KNOTS[i])/(KNOTS[i+1]-KNOTS[i])
    return i,v

def log_sample(e,k):
    if k==0: return np.log(e)
    z=k*e
    if k>0: return z+np.log(-np.expm1(-z))-np.log(k)
    return np.log(-np.expm1(z))-np.log(-k)

def survival(logu,k):
    """Survival and derivative with respect to log bound."""
    if k==0:
        x=np.exp(np.minimum(logu,700)); s=np.exp(-x); return s,-x*s
    if k>0:
        t=np.log(k)+logu; s=np.exp(-np.logaddexp(0,t)/k)
        return s,-s*np.exp(-np.logaddexp(0,-t))/k
    t=np.minimum(0.,np.log(-k)+logu); p=-np.expm1(t)
    return p**(-1/k),-np.exp(t)*p**(-1/k-1)/(-k)
