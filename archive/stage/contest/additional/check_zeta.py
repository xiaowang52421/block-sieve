"""Independent checks for shared_zeta.py, including real nontrivial short tables."""
import argparse
from collections import Counter
from math import isqrt
from random import Random
from check_word import reference
from packet_word import factor_lists
from shared_zeta import PackedArithmetic,ZetaInterval,zeta_solve
from word_exact import sieve_range


def check_tables(rng):
    count=0
    for mod,budget in [(4,8),(8,6),(9,8),(16,8),(25,8)]:
        op=PackedArithmetic(mod,budget)
        def pack(x):
            return sum(v<<(op.bits*j) for j,v in enumerate(x))
        for _ in range(200):
            x=[rng.randrange(mod) for _ in range(op.lanes)]
            y=[rng.randrange(mod) for _ in range(op.lanes)]
            a,b=pack(x),pack(y)
            assert op.add(a,b)==pack([(i+j)%mod for i,j in zip(x,y)])
            assert op.sub(a,b)==pack([(i-j)%mod for i,j in zip(x,y)])
            assert op.mul(a,b)==pack([(i*j)%mod for i,j in zip(x,y)])
            count+=3
    print("Packed binary operations",count,flush=True)


def check_local(rng):
    stats=Counter()
    total=0
    for cap,T,budget in [(2,1,8),(2,3,8),(3,1,8),(2,2,6),(17**2,7,8)]:
        m=24
        l=23
        fac,primes=factor_lists(m)
        for final in [False,True]:
            f=[0]+[rng.randrange(cap) for _ in range(m)]
            g=[0]+[rng.randrange(cap) for _ in range(m)]
            A=[0]+[rng.randrange(128) for _ in range(m)]
            C=[0]+[-rng.randrange(128) for _ in range(l)]
            hi=m*m
            low=hi//7
            want=[[0]*(l+1) for _ in range(3)]
            for x in range(1,m+1):
                for y in range(1,m+1):
                    for t in range(1,l+1):
                        if not low<=x*y*t<=hi:
                            continue
                        z=(A[x]+A[y]+C[t])%16
                        if final and 1<=z<=4:
                            kind=0
                        elif not final and C[t]&1 and z==0:
                            kind=1
                        elif not final and A[x]&A[y]&1 and z==(-(C[t]&1))%16:
                            kind=2
                        else:
                            continue
                        want[kind][t]=(want[kind][t]+f[x]*g[y])%cap
            obj=ZetaInterval(fac,f,g,A,C,cap,final,hi.bit_length(),T,budget,stats)
            for _,factors in sieve_range(low,hi,primes,m):
                obj.process(factors)
            got=obj.recover()
            assert got==want,(cap,T,budget,final)
            total+=hi-low+1
    assert stats["max_lanes"]==4 and stats["direct_v"]>0
    print("Explicit mixed-interval integers",total,dict(stats),flush=True)


def check_complete(rng,large):
    stats=Counter()
    count=0
    jobs=[(n,[2,3,10,17,998244353][n%5]) for n in range(1,300)]
    jobs+=[(k*k+i,2 if i==1 else 6) for k in (17,33,67,101) for i in (-1,0,1,k)]
    jobs+=[(1301,998244353),(99991,3)]
    if large:
        jobs+=[(1048576,2),(1048583,998244353)]
    for n,b in jobs:
        m=isqrt(n)
        d=m+n//(m+1)
        F=[0]+[rng.randrange(b) for _ in range(d)]
        G=[0]+[rng.randrange(b) for _ in range(d)]
        got=zeta_solve(n,F,G,b,stats=stats)
        assert got==reference(n,F,G,b),(n,b)
        count+=d
    if large:
        assert stats["alias_outputs"]>0
    print("Complete tables",len(jobs),"outputs",count,"max_n",max(n for n,_ in jobs))
    print("Coverage",dict(stats))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    parser=argparse.ArgumentParser()
    parser.add_argument("--large",action="store_true")
    args=parser.parse_args()
    rand=Random(20261226)
    check_tables(rand)
    check_local(rand)
    check_complete(rand,args.large)
