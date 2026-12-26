"""Integral, unitriangular basis adapted to the doubling filtration (B2--B6).
All x indices in this file are zero based indices in increasing quotient order.
An extra vertex d represents the zero vector. Standard Python only."""
from math import log2, isqrt
from bisect import bisect_left
from collections import Counter, defaultdict
from random import Random
from verify_lifts import data

def basis(n):
    D = data(n)
    d = len(D)
    pos = {x:i for i,x in enumerate(D)}
    J=n.bit_length()
    def prod(i,t):
        if i==d or D[i]*t>n:return d
        return d-1-pos[n//(D[i]*t)]
    power=[[prod(i,1<<a) for i in range(d)] for a in range(J+1)]
    R=[sorted(set(col)-{d}) for col in power]
    # I_a has coordinate basis R[a].  Within I_a each K_b contributes
    # consecutive differences in each nonzero fiber, and each overflowing unit.
    levels=defaultdict(list)
    for a in range(J):
        for b in range(1,J+1):
            prev=None
            for i in R[a]:
                q=power[b][i]
                if q==d:levels[a-b+1].append((i,d))
                elif prev is not None and q==power[b][prev]:
                    levels[a-b+1].append((prev,i))
                prev=i
    # Keep the largest representative. The links never need path compression
    # in the output forest. Use a separate compressed array while constructing.
    link=[None]*d
    root=list(range(d+1))
    wt=[None]*d
    def find(i):
        while root[i]!=i:
            root[i]=root[root[i]]
            i=root[i]
        return i
    for h in sorted(levels,reverse=True):
        for x,y in levels[h]:
            i,j=sorted((find(x),find(y)))
            if i<j:
                assert link[i] is None
                link[i]=root[i]=j
                wt[i]=h
    assert all(x is not None for x in link)
    rank=[len(c) for c in R]+[0]
    counts=Counter()
    for l in range(1,J+1):
        blocks=rank[l-1]-2*rank[l]+rank[l+1]
        for j in range(l):counts[2*j+1-l]+=blocks
    assert counts==Counter(wt)
    # Check the prefix discrepancy in (B4), in integer weights.
    proxy=[0]*d
    for row in R[1:]:
        for j in row:
            proxy[j]+=1
            proxy[d-1-j]-=1
    mx=k=0
    for x,y in zip(wt,proxy):
        k+=x-y
        mx=max(mx,abs(k))
    assert k==0 and mx<=2*J*(J+1)
    # Pairing is nondegenerate and order reversed, so the weight flag is too.
    assert wt==[-v for v in reversed(wt)]
    assert sum(t*t for t in wt)==2*sum(i*t for i,t in enumerate(rank))
    return D,link,wt,prod,mx

def check(n,rng):
    D,L,H,prod,mx=basis(n)
    d=len(D)
    def desc(i):
        while i<d:
            yield i
            i=L[i]
    def image(i,t):
        out=Counter(desc(prod(i,t)))
        out.subtract(desc(prod(L[i],t)))
        return [j for j,v in out.items() if v]
    if n<4000:
        inputs=((i,t) for t in D[1:] for i in range(d))
    else:
        inputs=((rng.randrange(d),rng.choice(D[1:])) for _ in range(5000))
    used=0
    for i,t in inputs:
        for j in image(i,t):assert H[j]>=H[i]+2,(n,i,j,t)
        used+=1
    # Applying the basis map and its inverse uses at most d additions each.
    v=[rng.randrange(-10,11) for _ in D]
    b=v[:]
    for i,j in enumerate(L):
        if j!=d:b[j]-=v[i]
    for i,j in enumerate(L):
        if j!=d:b[j]+=b[i]
    assert b==v
    w=[log2(D[i]/D[-1-i])/2 for i in range(d)]
    var=sum(x*x for x in H)/(4*d)
    cov=sum(x*y for x,y in zip(H,w))/(2*d)
    return n,d,used,mx,var,cov

if __name__=='__main__':
    rng=Random(20261224)
    print('n,d,tests,max_prefix_discrepancy,variance,covariance')
    for n in [*range(2,301),511,512,513,900,1023,1024,1025,2048,3600,4096,
              23520,65535,65536,65537,100000,1000000,10000000,100000000]:
        print(*check(n,rng),sep=',')

