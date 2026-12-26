"""Cross-check every layer of word_exact.py; no external dependencies."""
from collections import Counter
from math import isqrt
from random import Random
from word_exact import (direct_rows, exact_product, labels, limb_product, lowlog,
                        packed_rows, sieve_range, small_primes, solve)


def reference(n, F, G, b):
    m = isqrt(n)
    l = n//(m+1)
    out = [0]
    for t in list(range(1,m+1))+[n//i for i in range(l,0,-1)]:
        r = isqrt(t)
        z = -F[r]*G[r]
        for i in range(1,r+1):
            u = t//i
            j = u if u<=m else m+l+1-n//u
            z += (F[i]-F[i-1])*G[j] + (G[i]-G[i-1])*F[j]
        out.append(z % b)
    return out


def check_fft(rng):
    tested=0
    for bits in [1, 17, 61, 115, 319, 640]:
        for h in range(9):
            a = [rng.getrandbits(bits) for _ in range(1<<h)]
            b = [rng.getrandbits(bits) for _ in range((1<<h)+1)]
            want = [0]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    want[i+j] += x*y
            assert exact_product(a,b)==want
            tested += 1
    print("FFT exact products",tested)


def check_limbs(rng):
    tested=0
    for bits in [5, 16, 64, 128, 513, 1025]:
        for h in range(9):
            for _ in range(2):
                x = [rng.getrandbits(bits) for _ in range(1<<h)]
                y = [rng.getrandbits(bits) for _ in range(1<<h)]
                z = limb_product(x,y,bits)
                def join(a):
                    return sum(v << (i*bits) for i,v in enumerate(a))
                assert join(x)*join(y)==join(z)
                tested += 1
    print("Karatsuba exact products",tested)


def check_labels():
    tested=0
    for h in range(12):
        for x in [*range(1,257), 997, 65536, 65537, 999999937, 10**12]:
            a=lowlog(x,h,x.bit_length()+h+4)
            assert (1 << a) <= x**(1<<h) < (1 << (a+2))
            tested+=1
    for n in [37,139,2003,24015,76543]:
        m=isqrt(n)
        S=1 << (m-1).bit_length()
        A,C=labels(n,S,m,n//(m+1))
        for i,a in enumerate(A[1:],1):
            assert (1 << (2*a-3)) < i**(2*S) <= (1 << (2*a)) if a>=2 else i==1
            tested += 1
        for t,c in enumerate(C[1:],1):
            assert (t**(2*S) << (-2*c)) <= n**(2*S) < (t**(2*S) << (3-2*c))
            tested += 1
    print("Log interval inequalities",tested)


def local_table(rows,cap):
    table=Counter()
    for t,z,both,w in rows:
        key=t,z,both
        table[key]=(table[key]+w)%cap
    return +table


def check_local(rng):
    tested=0
    stats=Counter()
    for v in [1,4,6,16,30,36,64,72,105,180,192,420,900,1155,2100,5040,30030]:
        fac=next(sieve_range(v,v,small_primes(isqrt(v)),1))[1]
        for k,b in [(0,2),(1,12),(3,998244353)]:
            m=v if v<10000 else isqrt(v)
            A=[0]+[rng.randrange(1000) for _ in range(m)]
            f=[0]+[rng.randrange(b) for _ in range(m)]
            g=[0]+[rng.randrange(b) for _ in range(m)]
            cap=b**(k+1)
            a=direct_rows(fac,A,f,g,cap,stats)
            p=packed_rows(fac,A,f,g,cap,16384,stats)
            assert local_table(a,cap)==local_table(p,cap)
            tested += 1
    print("Mixed-radix tables",tested,dict(stats))


def check_complete(rng):
    statistics=Counter()
    tests=0
    cells=0
    jobs = [(i,16) for i in range(1,400)]
    jobs += [(rng.randrange(400,18000),16) for _ in range(24)]
    jobs += [(i,0) for i in [1,2,7,16,25,37,100,175,251,270,429,1009]]
    jobs += [(k*k+i,24) for k in [63,100,127,180,257] for i in (-1,0,1,k-1,k)]
    jobs += [(1000000,32)]
    for n,ratio in jobs:
        b=[2,3,10,17,998244353][tests%5] if n!=1000000 else 998244353
        m=isqrt(n)
        d=m+n//(m+1)
        F=[0]+[rng.randrange(b) for _ in range(d)]
        G=[0]+[rng.randrange(b) for _ in range(d)]
        if tests%19==4:
            F=[(-i)%b for i in range(d+1)]
            G=[(i*i)%b for i in range(d+1)]
        got=solve(n,F,G,b,stats=statistics,direct_ratio=ratio,block_scale=8 if ratio==0 else 1)
        assert got==reference(n,F,G,b),(n,b,ratio)
        tests += 1
        cells += d
    assert all(statistics[k]>0 for k in ["packed_v","direct_v","all_alias_terms","odd_alias_terms","final_terms"])
    print("Complete tables",tests,"outputs",cells,"max_n",max(n for n,_ in jobs))
    print("Coverage",dict(statistics))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    rand=Random(20261226)
    check_fft(rand)
    check_limbs(rand)
    check_labels()
    check_local(rand)
    check_complete(rand)
