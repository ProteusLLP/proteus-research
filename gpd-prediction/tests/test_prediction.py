import numpy as np
import pytest
from scipy.stats import genpareto
from gpd_prediction import fit, upper_bound, log_factor, available_grid
from gpd_prediction.core import fit_batch, log_quantile, log_sample, survival, profile

@pytest.mark.parametrize('shape',[-.5,-.1,0,.5,2,12,25,50])
def test_fit(shape):
    x=genpareto.rvs(shape,size=100,random_state=np.random.default_rng(7))
    k,s=fit(x); kk,ss=fit(x*3.7)
    assert k>=-1
    if shape>=12: assert k>0
    np.testing.assert_allclose([kk,ss],[k,s*3.7],rtol=1e-5,atol=1e-6)
    logs=np.sort(np.log(x))[None,:]
    a=fit_batch(logs,.5)[0]; b=fit_batch(logs,.1)[0]
    np.testing.assert_allclose(a,b,rtol=2e-4,atol=2e-4)

@pytest.mark.parametrize('shape',[-.5,0,.5,10])
def test_quantile_and_survival(shape):
    q=log_quantile(shape,np.log(2),.005)
    np.testing.assert_allclose(np.exp(q),genpareto.ppf(.995,shape,scale=2),rtol=1e-12)
    s,d=survival(q-np.log(2),shape)
    np.testing.assert_allclose(s,.005,rtol=1e-11)
    eps=1e-5
    np.testing.assert_allclose(d,(survival(q-np.log(2)+eps,shape)[0]-survival(q-np.log(2)-eps,shape)[0])/(2*eps),rtol=1e-5)

def test_table_and_bound():
    row=next(r for r in available_grid() if r['accepted']=='1')
    n,a=int(row['n']),float(row['alpha']); x=np.random.default_rng(7).exponential(size=n)
    assert log_factor(n,a,0)==pytest.approx(float(row['h8']))
    u=upper_bound(x,1-a)
    assert upper_bound(3.7*x+5,1-a,threshold=5)==pytest.approx(3.7*u+5,rel=2e-5)
    with pytest.raises(ValueError): log_factor(2,a,0)
    with pytest.raises(ValueError): upper_bound([0,1])

def test_interpolation():
    rows=available_grid(); ns=sorted({int(r['n']) for r in rows}); aa=sorted({float(r['alpha']) for r in rows})
    a=aa[len(aa)//2]; n0,n1=ns[0:2]; n=(n0+n1)//2
    w=(1/n-1/n1)/(1/n0-1/n1)
    expected=w*log_factor(n0,a,.13,allow_unvalidated=True)+(1-w)*log_factor(n1,a,.13,allow_unvalidated=True)
    assert log_factor(n,a,.13,allow_unvalidated=True)==pytest.approx(expected)


def test_highest_coverage():
    x=np.random.default_rng(27).exponential(size=750)
    assert np.isfinite(upper_bound(x,.9995,return_log=True))

def test_provisional_guard():
    r=next(r for r in available_grid() if r['accepted']=='0')
    n,a=int(r['n']),float(r['alpha'])
    with pytest.raises(ValueError,match='Provisional'): log_factor(n,a,.2)
    assert np.isfinite(log_factor(n,a,.2,allow_unvalidated=True))
