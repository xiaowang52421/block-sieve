"""End-to-end executable interface for W14--W25 (Python 3.10+).

The one missing linear-time subroutine has the signature
    window(n, width, f, g, modulus) -> [0, B_1, ..., B_A].
f and g are zero-padded at position zero. B_t sums f[x]*g[y] over
n-width < x*y*t <= n. The explicit reference implementation uses
ordinary prefix sums, hence is quadratic. This file verifies the reduction;
it does not implement the asymptotic word-time claim.
"""
from collections import Counter, defaultdict
from math import isqrt
from random import Random

from folded import endpoints, oracle, exterior, sieve, diff, factored_interval, plain_fiber
from labels import FixedLog
from outer import outer_maps


def reference_window(n, width, f, g, modulus):
    A = len(f)-1
    sums = [0]*(A+1)
    for i in range(1,A+1):
        sums[i] = sums[i-1]+g[i]
    out = [0]*(A+1)
    for x in range(1,A+1):
        if not f[x]:
            continue
        for t in range(1,A+1):
            lo = min(A,(n-width)//(x*t))
            hi = min(A,n//(x*t))
            out[t] += f[x]*(sums[hi]-sums[lo])
    return [v%modulus for v in out]


def floor_main(n, f, g, scale, depth, period_factor, modulus, counts):
    # Sparse products evaluate exactly the same coefficients as W2--W4.
    A = len(f)-1
    log = FixedLog(n)
    X = [0]+[log.upper(i,1,scale) for i in range(1,A+1)]
    Z = [0]+[log.upper(i,n,scale) for i in range(1,A+1)]
    factors = sieve(isqrt(n))
    primes = [i for i in range(2,len(factors)) if factors[i] == [(i,1)]]
    answer = [0]*(A+1)
    for j in reversed(range(depth+1)):
        a = [-((-z)>>j) for z in X]
        c = [-((-z)>>j) for z in Z]
        s = scale >> j
        if j == depth:
            sums = defaultdict(int)
            for x in range(1,A+1):
                for y in range(1,A+1):
                    sums[a[x]+a[y]] += f[x]*g[y]
            for t in range(1,A+1):
                answer[t] = sum(v for e,v in sums.items() if e+c[t] <= 0) % modulus
            continue
        divisor_bits = period_factor*depth
        period = s*divisor_bits
        w = [max(0,(-v)//period) for v in c]
        accum = [0]*(A+1)
        # Form integer products and fold the high powers of the polynomial variable.
        for ax in range(2):
            for ay in range(2):
                U,V = defaultdict(int),defaultdict(int)
                for i in range(1,A+1):
                    high,low = divmod(a[i],period)
                    if a[i]%2 == ax:
                        U[low] += f[i]*modulus**high
                    if a[i]%2 == ay:
                        V[low] += g[i]*modulus**high
                folded = defaultdict(int)
                for u,v in U.items():
                    for i,z in V.items():
                        carry,slot = divmod(u+i,period)
                        folded[slot] += v*z*modulus**carry
                for t in range(1,A+1):
                    for q in range(1-(ax+ay+c[t]%2),1):
                        order,slot = divmod(q-c[t],period)
                        if order >= 0:
                            accum[t] += folded[slot]*modulus**(w[t]-order)
        # Explicitly enumerate low aliases. A small period_factor stresses this branch.
        for k in range(1,max(w)+1):
            denominator = 1 << (k*divisor_bits)
            lo = max(1,-(-(n*(s-8))//(s*denominator)))
            hi = n//denominator
            lower = [0]*(A+1)
            for v,factors_v in factored_interval(lo,hi,primes):
                plain_fiber(v,factors_v,A,f,g,a,c,period,k,False,modulus**(k+1),lower)
            for t in range(1,A+1):
                if lower[t]:
                    assert w[t] >= k
                    accum[t] -= lower[t]*modulus**(w[t]-k)
                    counts["low digit subtractions"] += 1
        for t in range(1,A+1):
            result,rem = divmod(accum[t],modulus**w[t])
            assert rem == 0 and result >= 0
            answer[t] = (answer[t]+result)%modulus
    for t in range(1,A+1):
        assert answer[t] == sum(f[x]*g[y] for x in range(1,A+1)
                                for y in range(1,A+1) if X[x]+X[y]+Z[t]<=0)%modulus
    return answer, X, Z


def reduce_to_window(n, F, G, modulus, width, window, *, K, z, D, depth, period_factor):
    """Finite parameters are explicit so tests can force all asymptotic branches."""
    if n < 4 or not 0 < width < n or modulus < 2 or depth < 1 or period_factor < 1:
        raise ValueError("Invalid n, width, modulus or grid parameter")
    xs = endpoints(n)
    if set(xs) != set(F) or set(xs) != set(G):
        raise ValueError("Both inputs must give every quotient endpoint, with no extra keys")
    m = isqrt(n)
    if K < 2:
        raise ValueError("The cutoff divisor K must be at least two")
    A = (m+K-1)//K
    M = n//(A+1)
    if not (1 < D < 1 << z < 1 << K and K < 1 << z and M//(1 << z) <= m and M//D <= m):
        raise ValueError("The finite routing cutoffs do not meet the test conditions")
    unit = 1 << depth
    scale = unit*((5*n+width*unit-1)//(width*unit))
    if (n-width)**scale*256 <= n**scale:
        raise ValueError("The chosen small example is outside the 16-residue margin")
    counts = Counter()
    F,G = {0:0,**F},{0:0,**G}
    f,g = diff(F,m,modulus),diff(G,m,modulus)
    whole = exterior(n,xs,F,G,f,g,sieve(m),modulus)
    # First t>A, then x>A, then y>A with x<=A. Only the first used t>A.
    left,_,high_t = outer_maps(n,K,z,D,modulus,f,g,f,counts)
    _,right,_ = outer_maps(n,K,z,D,modulus,f[:A+1]+[0]*(m-A),g,g,counts)
    for t in range(A+1,m+1):
        whole[t] += high_t[t]
    for t in range(1,A+1):
        whole[t] += left[t]+right[t]
    main,X,Z = floor_main(n,f[:A+1],g[:A+1],scale,depth,period_factor,modulus,counts)
    for t in range(1,A+1):
        whole[t] += main[t]
    for ax in range(16):
        u = [f[i] if X[i]%16 == ax else 0 for i in range(A+1)]
        if not any(u):
            continue
        for ay in range(16):
            v = [g[i] if X[i]%16 == ay else 0 for i in range(A+1)]
            if not any(v):
                continue
            res = window(n,width,u,v,modulus)
            if len(res) != A+1 or res[0] != 0:
                raise ValueError("Window answer must use the same one-based indexing")
            counts["window calls"] += 1
            for t in range(1,A+1):
                if 1 <= (ax+ay+Z[t])%16 <= 6:
                    whole[t] += res[t]
                    counts["effective corrections"] += int(res[t]%modulus != 0)
    return {n//t:whole[t]%modulus for t in xs},counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(73685)
    totals = Counter()
    last = 0
    peak = 0
    for j,m in enumerate((50,64,87,100,125,192,255,256,280,360,512,625,800,1000,1200)):
        for i,b in enumerate((2,3,6,17,998244353)):
            n = m*m+[0,m,2*m,1,rng.randrange(2*m+1)][i]
            K,z,D = [(4,3,5),(5,3,6),(6,3,7),(7,4,9),(9,4,11)][i]
            F,G = ({x:rng.randrange(b) for x in endpoints(n)} for _ in range(2))
            depth = 2+(j%2)
            width = min((j%4+1)*m,n//(4*(1<<depth)))
            ans,counts = reduce_to_window(n,F,G,b,width,reference_window,K=K,z=z,D=D,
                                        depth=depth,period_factor=(1,2,3,16)[j%4])
            assert ans == oracle(n,F,G,b), (n,b)
            assert counts["window calls"] <= 256
            totals.update(counts)
            peak = max(peak,counts["window calls"])
            totals["tables"] += 1
            totals["outputs"] += len(ans)
            last = max(last,n)
    assert min(totals[k] for k in ("low digit subtractions","effective corrections","short_prefix",
                                   "medium_prime","large_prime","square_exception")) > 0
    print("PASS full reduction with explicit quadratic window")
    print("largest n",last,"peak window calls",peak)
    for k in sorted(totals):
        print(k,totals[k])

