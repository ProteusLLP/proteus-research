import numpy as np
import pytest
from scipy.stats import genextreme
from gev_prediction import fit,upper_bound,log_factor,available_grid
from gev_prediction.core import g_quantile,survival,fit_batch

@pytest.mark.parametrize('k',[-.5,-.2,0,.5,1,2])
def test_quantile_and_survival(k):
    q=g_quantile(k,.005)
    assert q==pytest.approx(genextreme.ppf(.995,-k),rel=1e-10)
    s,d=survival(q,k)
    assert s==pytest.approx(.005,rel=1e-10)
    eps=1e-6
    assert d==pytest.approx((survival(q+eps,k)[0]-survival(q-eps,k)[0])/(2*eps),rel=1e-6)

@pytest.mark.parametrize('k',[-.5,0,.5,1,2])
def test_fit(k):
    x=genextreme.rvs(-k,size=100,random_state=np.random.default_rng(123)); a,m,s=fit(x)
    b,mm,ss=genextreme.fit(x)
    assert genextreme.nnlf((-a,m,s),x)<=genextreme.nnlf((b,mm,ss),x)+1e-5
    aa,mmm,sss=fit(3.5*x+7)
    np.testing.assert_allclose([aa,mmm,sss],[a,3.5*m+7,3.5*s],atol=2e-5,rtol=2e-5)
    np.testing.assert_allclose(fit_batch(np.sort(x)[None,:])[0],[a,m,s])

def test_endpoint():
    assert survival(3,-.5)[0]==0
    assert survival(-3,.5)[0]==1

def test_table():
    row=next(r for r in available_grid() if r['accepted']); n,a=row['n'],row['alpha']
    x=np.random.default_rng(9).gumbel(size=n)
    u=upper_bound(x,1-a)
    assert upper_bound(4*x-9,1-a)==pytest.approx(4*u-9,rel=2e-5)
    assert log_factor(n,a,0)==pytest.approx(row['log_factors'][5])
    with pytest.raises(ValueError): log_factor(2,a,0)
    with pytest.raises(ValueError): fit([1,1,1,1,1])

def test_interpolation():
    n0,n1=30,50; n=40; a=.1; w=(1/n-1/n1)/(1/n0-1/n1)
    assert log_factor(n,a,.13,allow_unvalidated=True)==pytest.approx(w*log_factor(n0,a,.13,allow_unvalidated=True)+(1-w)*log_factor(n1,a,.13,allow_unvalidated=True))
