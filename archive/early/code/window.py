"""Finite check of the two window equivalences and the central rank witnesses.
Uses exact integer powers for the formal-grid test. The window oracle is a
direct sum here. It is NOT a solution of the remaining linear-time problem.
"""
from collections import defaultdict
from math import isqrt
from random import Random
from folded import endpoints, oracle, FixedLog


def masses(F,D,b):
    out = {}
    prev = 0
    for i in D:
        out[i] = (F[i]-prev) % b
        prev = F[i]
    return out


def difference_oracle(n, W, f, g, inputs, outputs, b):
    """Call two ordinary block products after compressing to the right endpoints."""
    result = dict.fromkeys(outputs,0)
    for upper,sign in [(n,1),(n-W,-1)]:
        D = endpoints(upper)
        def compress(a):
            A = dict.fromkeys(D,0)
            for x in inputs:
                if x <= upper:
                    A[upper//(upper//x)] += a[x]
            s = 0
            for d in D:
                s += A[d]
                A[d] = s % b
            return A
        full = oracle(upper,compress(f),compress(g),b)
        for t in outputs:
            if t <= upper:
                result[t] = (result[t]+sign*full[upper//t])%b
    return result


def test_reduction(n, W, b, rng, word, hits):
    m = isqrt(n)
    K = isqrt(m.bit_length())
    I = list(range(1,(m+K-1)//K+1)) if word else endpoints(n)
    F,G = ({x:rng.randrange(b) for x in I} for _ in range(2))
    f,g = masses(F,I,b),masses(G,I,b)
    if word:
        J = (m.bit_length()-1).bit_length()
        unit = 1 << J
        S = ((5*n+unit*W-1)//(unit*W))*unit
        logs = FixedLog(n)
        X = {x:logs.upper(x,1,S) for x in I}
        C = {t:logs.upper(t,n,S) for t in I}
        modulus = 16
        # The driver chooses small finite widths with the stated margin.
        assert (n-W)**S * 256 > n**S, (n,W,S)
    else:
        # Natural log scale S = scale/ln(2). Pick a rational binary scale
        # so that 2/S < W/n and S*ln(1-W/n)>-4 with floor-free comparisons.
        scale = (2*n+W-1)//W
        X = {x:(x**scale-1).bit_length() for x in I}
        C = {t:1-(n**scale//(t**scale)).bit_length() for t in I}
        modulus = 8
        assert ((n-W)**scale << 4) > n**scale
        assert ((n-W)**scale << 2) < n**scale
    # Apply all masked window oracles in a single direct traversal.
    bins = defaultdict(int)
    for x in I:
        for y in I:
            bins[X[x]+X[y]] += f[x]*g[y]
    win = difference_oracle(n,W,f,g,I,I,b)
    for t in I:
        groups = defaultdict(int)
        target = 0
        for x in I:
            q = n//(x*t)
            if q:
                target += f[x]*G[min(q,I[-1]) if word else q]
            for y in I:
                if n-W < x*y*t <= n:
                    groups[X[x]%modulus,X[y]%modulus] += f[x]*g[y]
        assert sum(groups.values()) % b == win[t]
        main = sum(v for deg,v in bins.items() if deg+C[t] <= 0)
        extra = sum(v for (a,d),v in groups.items()
                    if 1 <= (a+d+C[t]) % modulus <= (6 if word else 2))
        assert (main+extra-target) % b == 0,(n,W,b,t,word)
        hits["outputs"] += 1
        hits["nonzero correction"] += int(extra%b != 0)
    hits["word" if word else "formal"] += 1


def pivots(m):
    n = m*m+2*m
    K = isqrt(m.bit_length())
    A = (m+K-1)//K
    W = (3*n+A-1)//A
    lo = (2*n+A*A-1)//(A*A)
    hi = (A*(n-3*A*A))//n
    count = 0
    for x in range(lo,hi+1):
        t = (n+x*A-1)//(x*A)
        y = n//(x*t)
        assert 1 <= t <= A and 1 <= y <= A
        assert n-W < x*y*t <= n < (x+1)*y*t
        count += 1
    return A,count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(71123)
    hits = defaultdict(int)
    for n in [*range(64,129),196,255,256,257,400,511,512,999,1024,2048,3024,4095,4096,4097,8192,10000]:
        for b in (2,6,17,998244353):
            W = isqrt(n)*(1+rng.randrange(2))
            for word in (False,True):
                unit = 1 << ((isqrt(n).bit_length()-1).bit_length())
                width = min(W,n//(4*unit)) if word else W
                test_reduction(n,width,b,rng,word,hits)
    print(dict(hits))
    assert hits["word"] and hits["formal"] and hits["nonzero correction"]
    for m in (1_000,10_000,100_000,1_000_000,10_000_000):
        A,count = pivots(m)
        print(f"m={m} A={A} verified_pivots={count}")

