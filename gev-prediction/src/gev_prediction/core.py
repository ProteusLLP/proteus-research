"""Location-scale equivariant GEV likelihood and prediction primitives.

Shape xi is positive for heavy tails (opposite to scipy.stats.genextreme.c).
"""
import numpy as np
from numba import njit, prange

KNOTS=np.array([-.9,-.65,-.5,-.35,-.2,0.,.2,.4,.65,.9,1.2,1.6,2.2,3.])

@njit(cache=True)
def _objective(p,x):
    mu,ls,k=p
    if k<-.9 or k>5 or abs(ls)>50: return np.inf
    s=np.exp(-ls); v=0.
    for i in range(len(x)):
        z=(x[i]-mu)*s; t=k*z
        if t<=-1: return np.inf
        if abs(t)<1e-6: h=z*(1-t/2+t*t/3)
        else: h=np.log1p(t)/k
        if h<-700: return np.inf
        v+=(1+k)*h+np.exp(-h)
    return ls+v/len(x)

@njit(cache=True)
def _quantile(x,p):
    t=p*(len(x)-1); i=int(t)
    return x[i]+(x[min(i+1,len(x)-1)]-x[i])*(t-i)

@njit(cache=True)
def _nm(x,p):
    simplex=np.empty((4,3)); simplex[0]=p
    for i in range(3):
        q=p.copy(); q[i]+=.15
        if not np.isfinite(_objective(q,x)):
            q=p.copy(); q[i]-=.15
        for _ in range(30):
            if np.isfinite(_objective(q,x)): break
            q=(q+p)/2
        simplex[i+1]=q
    vals=np.array([_objective(q,x) for q in simplex])
    for _ in range(280):
        ix=np.argsort(vals); simplex=simplex[ix]; vals=vals[ix]
        if np.max(np.abs(simplex[1:]-simplex[0]))<2e-6: break
        c=(simplex[0]+simplex[1]+simplex[2])/3
        r=2*c-simplex[3]; fr=_objective(r,x)
        if fr<vals[0]:
            e=c+2*(r-c); fe=_objective(e,x)
            if fe<fr: simplex[3]=e; vals[3]=fe
            else: simplex[3]=r; vals[3]=fr
        elif fr<vals[2]: simplex[3]=r; vals[3]=fr
        else:
            q=(c+r)/2 if fr<vals[3] else (c+simplex[3])/2
            fq=_objective(q,x)
            if fq<min(fr,vals[3]): simplex[3]=q; vals[3]=fq
            else:
                for i in range(1,4):
                    simplex[i]=(simplex[0]+simplex[i])/2; vals[i]=_objective(simplex[i],x)
    i=np.argmin(vals); return simplex[i],vals[i]

@njit(cache=True)
def _start(x,k,mu,s):
    if k>0: s=max(s,1.05*k*(mu-x[0]))
    if k<0: s=max(s,1.05*(-k)*(x[-1]-mu))
    return np.array([mu,np.log(max(s,1e-8)),k])

@njit(cache=True)
def fit_sorted(x):
    """Fit sorted finite nonconstant sample; return shape, location, scale."""
    med=_quantile(x,.5); width=_quantile(x,.75)-_quantile(x,.25)
    if width<=0: width=x[-1]-x[0]
    y=(x-med)/width
    a=_quantile(y,np.exp(-np.exp(1.))); b=_quantile(y,np.exp(-1.)); c=_quantile(y,np.exp(-np.exp(-1.)))
    k=0.
    if c>b and b>a: k=min(3.,max(-.75,np.log((c-b)/(b-a))))
    s=(c-a)/2 if abs(k)<1e-7 else (c-a)*k/(2*np.sinh(k))
    p,f=_nm(y,_start(y,k,b,s))
    # Retry from the Gumbel model when the first fit appears problematic.
    if not np.isfinite(f) or abs(p[2]-k)>1. or p[2]<-.85:
        q,g=_nm(y,_start(y,0.,b,.65))
        if g<f: p=q
    return p[2],med+width*p[0],width*np.exp(p[1])

@njit(cache=True,parallel=True)
def fit_batch(samples):
    out=np.empty((len(samples),3))
    for i in prange(len(samples)): out[i,0],out[i,1],out[i,2]=fit_sorted(samples[i])
    return out

def fit(sample):
    """Return (xi, mu, sigma) from all sample observations."""
    x=np.asarray(sample,dtype=float)
    if x.ndim!=1 or len(x)<5 or not np.all(np.isfinite(x)) or np.ptp(x)==0:
        raise ValueError('Need at least five finite nonconstant observations')
    return tuple(float(v) for v in fit_sorted(np.sort(x)))

def g_quantile(k,alpha):
    """Standardised upper quantile; alpha is noncoverage probability."""
    g=-np.log(-np.log1p(-alpha)); k=np.asarray(k); z=k*g
    with np.errstate(divide='ignore',invalid='ignore'):
        return np.where(abs(z)<1e-7,g*(1+z/2+z*z/6),np.expm1(z)/k)

def sample_from_gumbel(g,k):
    if k==0: return g
    return np.expm1(k*g)/k

def basis(k):
    """Linear interpolation with constant fitted-shape tails."""
    k=np.clip(k,KNOTS[0],KNOTS[-1]); i=np.clip(np.searchsorted(KNOTS,k,side='right')-1,0,len(KNOTS)-2)
    return i,(k-KNOTS[i])/(KNOTS[i+1]-KNOTS[i])

def survival(u,k):
    """Standard GEV survival and derivative with respect to u."""
    u=np.asarray(u); t=1+k*u
    if k==0: h=u
    else:
        with np.errstate(divide='ignore',invalid='ignore'):
            h=np.log1p(k*u)/k
        h=np.where(t>0,h,-np.inf if k>0 else np.inf)
    a=np.exp(np.minimum(-h,700)); s=-np.expm1(-a)
    d=-np.exp(np.minimum(-h-a,0.))
    if k!=0:
        with np.errstate(divide='ignore',invalid='ignore'): d=np.where(t>0,d/t,0.)
    return s,d
