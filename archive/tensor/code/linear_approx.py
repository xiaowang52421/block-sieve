"""G3: compute the inexact prefix product using three FFTs.  NumPy required.
S is an explicit experiment parameter. The proof's large absolute constant is not
calibrated here. Only the first function is the fast path. Verification is longer.
Input locations are in increasing D_n order, with no padding; output is in t order.
"""
from math import isqrt,log,ceil
import numpy as np
from verify_lifts import data

def setup(n,s):
    D=np.array(data(n),dtype=np.int64)
    A=np.ceil(s*np.log(D)).astype(np.int64)
    B=int(s*log(n))
    N=1<<(3*(B+1)).bit_length()
    assert 3*int(A[-1])<N
    V=np.exp(-A/(2*s))
    kernel=np.zeros(N)
    kernel[:B+1]=np.exp(np.arange(B+1)/(2*s))
    return D,A,B,N,V,np.fft.fft(kernel)/N

def linear_approx(n,s,F,G):
    """Approximate coefficient tensor only, not an exact integer algorithm."""
    D,A,B,N,V,c=setup(n,s)
    assert len(F)==len(G)==len(D)
    def layer(f):
        v=np.zeros(N,dtype=np.complex128)
        np.add.at(v,A,np.diff(f,prepend=0)*V)
        return np.fft.ifft(v,norm="forward")
    return np.fft.ifft(c*layer(F)*layer(G),norm="forward")[A]*V

def actual_sizes(A,N,V,c):
    # ||Delta^T v_j||_2^2 from the autocorrelation at consecutive labels.
    adj=np.zeros(N)
    np.add.at(adj,A[1:]-A[:-1],V[:-1]*V[1:])
    sq=2*(V@V)-V[0]**2-2*np.fft.fft(adj).real
    assert np.min(sq)>-1e-8
    return np.abs(c)*np.maximum(0,sq)*np.linalg.norm(V)

def gram(vectors):
    size=len(vectors[0][1])
    score=np.zeros(size,dtype=np.int64)
    for a,v in vectors:
        for b,w in vectors:
            score+=(a*b)*((v==w)&(v>=0))
    return int(score.sum())

def test(n,s):
    D,A,B,N,V,c=setup(n,s)
    d=len(D)
    rng=np.random.default_rng(n+s)
    F=rng.standard_normal(d);G=rng.standard_normal(d)
    out=linear_approx(n,s,F,G)
    f=np.diff(F,prepend=0)
    ext=np.append(G,0)
    exact=[];approx=[]
    err2=ref=0
    def diffrows(index,sign):
        return [(sign,index),(-sign,np.append(index[1:],-1))]
    for t,tag in zip(D,A):
        q=(n//int(t))//D
        p=np.searchsorted(D,q,side="right")-1
        assert np.array_equal(D[p[p>=0]],q[p>=0])
        r=np.searchsorted(A,B-int(tag)-A,side="right")-1
        exact.append(f@ext[p])
        approx.append(f@ext[r])
        ref+=gram(diffrows(p,1))
        err2+=gram(diffrows(p,1)+diffrows(r,-1))
    assert ref==sum(2*len(data(n//int(t)))-1 for t in D)
    assert np.max(abs(out-approx))<1e-7
    beta=actual_sizes(A,N,V,c)
    for j in (0,1,N//3,N-1):
        w=V*np.exp(2j*np.pi*j*A/N)
        direct=abs(c[j])*np.linalg.norm(w)**1*np.linalg.norm(np.diff(w,append=0))**2
        assert abs(beta[j]-direct)<1e-7
    cap=log(n)**2
    copies=np.ceil(beta/cap).astype(np.int64)
    active=copies>0
    assert (beta[active]/copies[active]).max()<=cap+1e-8
    assert copies.sum()<=N+beta.sum()/cap+1
    return [n,s,d,N,err2,ref,round((err2/ref)**0.5,8),round(np.max(abs(out-approx)),12),
            round(float(np.max(abs(out-exact))),5),round(float(beta.sum()),6),int(copies.sum())]
if __name__=='__main__':
    print("n,s,d,N,error_squared,norm_squared,relative_rms,grid_fft_error,max_sample_error,sum_beta,cap_copies")
    for n in [8,9,16,25,31,49,64,120,225,625,1024,4096,9999,65536,100000,250000,1000000]:
        for C in (16,64,256):
            s=ceil(C*isqrt(n)/log(n)**2)
            print(*test(n,s),sep=',',flush=True)

