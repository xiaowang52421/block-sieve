"""Independent finite checks for C, D, E, H. These check identities only."""
from itertools import product
from math import prod,log,exp,pi,sqrt,ceil
from random import Random
from collections import Counter
from verify_lifts import data
from prefix_energy import divisor_codes
import numpy as np

def weights(v):
    q=v
    primes=[]
    j=2
    while j*j<=q:
        if q%j==0:
            h=0
            while q%j==0:
                h+=1;q//=j
            primes.append((j,h))
        j+=1
    if q>1:primes.append((q,1))
    ds,cs,rad=divisor_codes(v)
    E=prod(3*sqrt(3)/2 if a==1 else (a+1)**1.5 for p,a in primes)
    wt=[prod(1/sqrt(2) if d%p==0 and a==1 else 1 for p,a in primes)
        for d in ds]
    assert abs(np.linalg.norm(wt)**3/wt[-1]-E)<1e-9
    h=len(ds);r=1<<(3*h-1).bit_length();s=1<<(rad-1).bit_length()
    for i,j,k in product(range(h),repeat=3):
        ok=(i+j+k+1)%r==h and (cs[i]+cs[j]+cs[k]-cs[-1])%s==0
        assert ok==(ds[i]*ds[j]*ds[k]==v)
        if ok:assert abs(wt[i]*wt[j]*wt[k]/wt[-1]-1)<1e-12
    return h**3

def ranks(n,rng):
    D=data(n)
    xset=[2,3,4]
    # First-pivot mixtures are deliberately permitted to use later pivot outputs.
    S=sorted(rng.sample(range(2,int((n/32)**.5)),8))
    pivot=sorted(rng.sample(S,4))
    marks=set()
    for t in pivot:
        coef={u:rng.choice([-1,0,1]) for u in S if u>t}
        coef[t]=1
        for x in xset:
            z=Counter()
            for u,v in coef.items():
                loc=n//(u*x)
                assert loc in D
                z[loc]+=v
            assert max(z)==n//(t*x) and z[max(z)]==1
            marks.add(max(z))
    return len(marks)

def factors(n,rng):
    # Two copies of a threshold; two directions share the same random tag row.
    b=2
    choices=range(2,9)
    small=[t for t in product(choices,repeat=3) if prod(t)<=n]
    sample=[tuple(zip(u,v)) for u,v in product(small,repeat=b)]
    q0=[n]*b
    stats=[0]*4
    for _ in range(30):
        S=[rng.uniform(2,5) for _ in q0]
        u,v=rng.random(),rng.random()
        size=log(n)*sum(S)
        w=(.96-size-u-v)%1
        K=int(size+u+v+w)
        def tag(X,h):
            return int(sum(s*log(x) for s,x in zip(S,X))+h)
        val=[{x:tag(x,h) for x in product(choices,repeat=2)} for h in (u,v,w)]
        cuts=[]
        for e in sample:
            a=tuple(V[x] for V,x in zip(val,e))
            assert sum(a)<=K
            if sum(a)==K:
                assert all(n-n/min(S)<prod(t)<=n for t in zip(*e))
                cuts.append((e,a))
        collisions=Counter((i,e[i],a) for e,a in cuts for i in range(3))
        bad=[any(collisions[i,e[i],a]>1 for i in range(3)) for e,a in cuts]
        stats[0]+=len(sample);stats[1]+=len(cuts);stats[2]+=sum(bad)
        # For each good edge, verify isolation against every competing label.
        for (e,a),fail in zip(cuts,bad):
            if fail:continue
            for f,d in cuts:
                if e==f:continue
                for i in range(3):
                    if e[i]==f[i]:
                        assert a[(i+1)%3]!=d[(i+1)%3] and a[(i+2)%3]!=d[(i+2)%3]
            stats[3]+=1
    return stats

if __name__=='__main__':
    rng=Random(9944)
    print("H1 weighted power-of-two character check:",sum(weights(v) for v in range(1,361)),"triples")
    ntrials=400
    print("D2 pivot positions over",ntrials,"mixtures:",sum(ranks(10000+100*i,rng) for i in range(ntrials)))
    rows=np.sum([factors(n,rng) for n in (32,45,60,81)],axis=0)
    assert rows[2]>0 and rows[3]>0
    print("E3 two-copy samples, equality, bad, good:",*rows)
    lo,hi=1.,4.
    for _ in range(70):
        k=(lo+hi)*.5
        if 1/k-1/(exp(k)-1)>1/3:lo=k
        else:hi=k
    C=exp(k/3)*(1-exp(-k))/(2*k)
    print("C and E constants:",k,C,2*C*C,C*sqrt(2*C))
    print("General gate constant:",5.8+(sqrt(2)+2/sqrt(3)+3/sqrt(6))/10)

