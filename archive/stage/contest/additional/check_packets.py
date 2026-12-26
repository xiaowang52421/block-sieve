"""Test the explicit word-packet construction. Add --large for a near alias."""
from collections import Counter
from math import isqrt
from random import Random
import argparse
from packet_word import (exterior, factor_lists, packet_chunk, packet_solve,
                         prime_labels, sieve_range)
from check_word import reference


def check_outer_and_logs(rng):
    tests=0
    for n in list(range(1,300))+[1001,9999,78904,10**6,1000028]:
        m=isqrt(n)
        l=n//(m+1)
        b=[2,3,12,127,998244353][n%5]
        F=[0]+[rng.randrange(b) for _ in range(m+l)]
        G=[0]+[rng.randrange(b) for _ in range(m+l)]
        fac,_=factor_lists(m)
        S=1<<max(4,(m-1).bit_length())
        A,C=prime_labels(n,S,m,l,fac)
        for i,a in enumerate(A[1:],1):
            u=i**(2*S)
            assert u<=1<<(2*a) and (a==1 or u>(1<<(2*a-3)))
        nn=n**(2*S)
        for t,c in enumerate(C[1:],1):
            u=t**(2*S)
            assert (u<<(-2*c))<=nn<(u<<(3-2*c))
        powers=[b**j for j in range(n.bit_length()+5)]
        f,g,got=exterior(n,F,G,b,fac,powers)
        want=[0]*(m+l+1)
        for x in range(1,m+1):
            for y in range(1,m//x+1):
                want[x*y]+=f[x]*g[y]
        for i in range(1,m+1):
            want[i]=(want[i]+want[i-1])%b
        for t in range(1,l+1):
            for i in range(1,l//t+1):
                j=m+l+1-i*t
                want[m+l+1-t]+=f[i]*(G[j]-G[m])+g[i]*(F[j]-F[m])
        assert [x%b for x in want]==[x%b for x in got]
        tests+=1
    print("Exterior and prime-label tables",tests,flush=True)


def check_local(rng):
    stats=Counter()
    tests=0
    for m in [7,10,15,31,47]:
        fac,primes=factor_lists(m)
        lo,hi=m*m-3*m,m*m
        pairs=[(2,0),(6,1)]
        if m<=10:
            pairs += [(17,3),(998244353,0),(998244353,2)]
        for b,k in pairs:
            l=m-(k&1)
            A=[0]+[rng.randrange(200) for _ in range(m)]
            C=[0]+[-rng.randrange(200) for _ in range(l)]
            f=[0]+[rng.randrange(b) for _ in range(m)]
            g=[0]+[rng.randrange(b) for _ in range(m)]
            cap=b**(k+1)
            want=[[0]*(l+1) for _ in range(3)]
            for x in range(1,m+1):
                for y in range(1,m+1):
                    for t in range(max(1,(lo-1)//(x*y)+1),min(l,hi//(x*y))+1):
                        z=(A[x]+A[y]+C[t])%16
                        if k==0 and 1<=z<=4:
                            lane=0
                        elif k and C[t]&1 and z==0:
                            lane=1
                        elif k and A[x]&A[y]&1 and z==(-(C[t]&1))%16:
                            lane=2
                        else:
                            continue
                        want[lane][t]=(want[lane][t]+f[x]*g[y])%cap
            for capacity in [3,1024]:
                fct=sieve_range(lo,hi,primes,m)
                got=packet_chunk(fct,fac,f,g,A,C,cap,capacity*b.bit_length()*hi.bit_length(),
                                 k==0,stats,hi.bit_length())
                assert got==want,(m,b,k,capacity)
                tests+=1
    assert stats["split"]>0 and stats["packet_fft"]>0 and stats["max_low"]>1
    print("Three mask types, independent triple oracle",tests,dict(stats),flush=True)


def check_complete(rng,large):
    stats=Counter()
    jobs=[(n,[2,3,12,17,998244353][n%5]) for n in range(1,130)]
    jobs+=[(q*q+e,2 if e<1 else 6) for q in [12,13,16,23,31,40] for e in [-1,0,1,q]]
    jobs+=[(10**4,2),(2027,998244353)]
    if large:
        jobs.append((1<<20,2))
    count=0
    for n,b in jobs:
        m=isqrt(n)
        d=m+n//(m+1)
        F=[0]+[rng.randrange(b) for _ in range(d)]
        G=[0]+[rng.randrange(b) for _ in range(d)]
        got=packet_solve(n,F,G,b,stats=stats)
        assert got==reference(n,F,G,b),(n,b)
        count+=d
    if large:
        assert stats["alias_outputs"] and stats["packet_fft"]
    print("Complete tables",len(jobs),"outputs",count,"max_n",max(n for n,_ in jobs))
    print("Coverage",dict(stats))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    parser=argparse.ArgumentParser()
    parser.add_argument("--large",action="store_true")
    rng=Random(20261226)
    args=parser.parse_args()
    check_outer_and_logs(rng)
    check_local(rng)
    check_complete(rng,args.large)
