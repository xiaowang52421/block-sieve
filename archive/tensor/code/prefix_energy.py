"""Numerical and integer checks for F2--F7.  Requires NumPy.
Command: python -B -X utf8 prefix_energy.py.  These are identity checks, not
measurements of asymptotic complexity or proofs of norm optimality."""
from math import isqrt,prod,log,pi,ceil,exp,sin
from itertools import product
import numpy as np
from verify_lifts import data

def divisor_codes(v):
    h=1;steps=[];divs=[1];r=v
    def factor(p,b):
        nonlocal h,divs
        divs=[d*p**a for a in range(b+1) for d in divs]
        h*=b+1;steps.append(h)
    p=2
    while p*p<=r:
        if r%p==0:
            b=0
            while r%p==0:r//=p;b+=1
            factor(p,b)
        p+=1
    if r>1:factor(r,1)
    assert sorted(divs)==[d for d in range(1,v+1) if v%d==0]
    C=[sum(i//p for p in steps) for i in range(h)]
    return divs,C,2*len(steps)+1

def verify_color(v):
    D,C,K=divisor_codes(v)
    h=len(D)
    for i,j,k in product(range(h),repeat=3):
        ok=(i+j+k+1)% (3*h)==h and (C[i]+C[j]+C[k]-C[-1])%K==0
        assert ok==(D[i]*D[j]*D[k]==v)
    return h**3

def tensor(n):
    D=data(n)
    m=isqrt(n)
    s=ceil(m*log(log(n))**0.5)
    B=int(s*log(n))
    N=4*(B+2)
    a=np.array([ceil(s*log(i)) for i in D])
    def add3(x):return x[:,None,None]+x[None,:,None]+x[None,None,:]
    def mul3(x):return x[:,None,None]*x[None,:,None]*x[None,None,:]
    Q=np.zeros(N)
    Q[:B+1]=np.exp(np.arange(B+1)/(2*s))
    c=np.fft.fft(Q)/N
    V=np.exp((-1/(2*s)+2j*pi*np.arange(N)[:,None]/N)*a[None,:])
    out=np.einsum('r,rx,ry,rt->xyt',c,V,V,V,optimize=True)
    assert np.max(abs(out-(add3(a)<=B)))<1e-9
    idx={v:i for i,v in enumerate(D)}
    energy=sum(abs(c)*np.linalg.norm(V,axis=1)**3)
    count=N
    for v in range(int(n*exp(-3/s))+1,n+1):
        divs,C,K=divisor_codes(v)
        h=len(divs)
        real=[i for i,x in enumerate(divs) if x in idx]
        where=[idx[divs[i]] for i in real]
        code=np.arange(h)
        phase=(np.arange(3*h)[:,None,None]*code[None,None,:]/(3*h)
              +np.arange(K)[None,:,None]*np.array(C)[None,None,:]/K)
        U=np.exp(2j*pi*phase.reshape(-1,h))
        w=U[:,-1].conj()/(3*h*K)
        u=U[:,real]
        block=np.einsum('r,ri,rj,rk->ijk',w,u,u,u,optimize=True)
        assert np.max(abs(block-(mul3(np.array(divs)[real])==v)))<1e-9
        low=ceil(s*log(v))
        # Recover the decision solely from the three residues.
        classes=[(i,j,k) for i,j,k in product(range(3),repeat=3)
                 if low+((i+j+k-low)%3)>B]
        for triple in classes:
            sets=[np.where(a[where]%3==z)[0] for z in triple]
            if not all(len(q) for q in sets):continue
            out[np.ix_(*(np.array(where)[q] for q in sets))]+=block[np.ix_(*sets)]
            count+=3*h*K
            energy+=prod(len(q)**0.5 for q in sets)
    want=(mul3(np.array(D))<=n).astype(float)
    # Take both prefix differences, including the last row and column.
    def diff(A):
        X=A.copy()
        X[:-1,:,:]-=X[1:,:,:]
        X[:,:-1,:]-=X[:,1:,:]
        return X
    err=np.max(abs(diff(want)-diff(out)))
    assert err<1e-9
    return err,count,energy

def kernel(z,R):
    if z==0:return 0
    return (1-sin(R*z)/(R*z))/z

def boxes():
    for X,Y,Z in [(4,24,320),(5,35,504),(9,64,1600)]:
        n=X*Y*Z
        R=6*Y
        dpos=dneg=0
        positive=negative=0.0
        for x in range(X,2*X):
            for y in range(Y,2*Y):
                for t in range(Z//8,Z+1):
                    p=(x*(y+1)*t>n>=x*y*t)
                    q=((x+1)*(y+1)*t>n>=(x+1)*y*t)
                    actual=sum((-1)**(i+j)*((x+i)*(y+j)*t<=n) for i,j in product(range(2),repeat=2))
                    assert actual==p-q
                    if p or q:
                        val=kernel(log(n/(x*y*t)),R)
                        assert val>=0
                        positive+=p*val
                        negative+=q*val
                        dpos+=p;dneg+=q
        assert positive>negative>0
        print(f"X={X} Y={Y} Z={Z} terms={dpos}+{dneg} pairing=({positive:.5f})-({negative:.5f})")
if __name__=='__main__':
    print("Mixed-radix triples verified",sum(verify_color(v) for v in range(1,501)))
    samples=[*range(4,61),72,90,100,120,144,169,180,196,210,225,240,256]
    rows=[tensor(n) for n in samples]
    print("Full tensors",len(samples),"max error",max(z[0] for z in rows))
    boxes()

