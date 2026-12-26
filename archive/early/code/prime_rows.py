"""Finite test of W12--W13 for all three maps over arbitrary fixed moduli.
Every lookup acting on a short vector is evaluated element by element.
Unpacking into natural integer order is deliberately charged separately.
"""
from bisect import bisect_right
from collections import defaultdict
from math import gcd
from random import Random

from folded import divisors, sieve


def smooth(limit, primes):
    def visit(u, start):
        yield u
        for i in range(start, len(primes)):
            if primes[i] > limit//u:
                break
            yield from visit(u*primes[i], i)
    yield from visit(1, 0)


def largest(fac):
    return fac[-1][0] if fac else 1


def zeta(a, edges, b, reverse=False, adjoint=False):
    for lo, hi in (reversed(edges) if reverse != adjoint else edges):
        target, source = (lo, hi) if adjoint else (hi, lo)
        for j in range(min(len(a[target]), len(a[source]))):
            for lane, x in enumerate(a[source][j]):
                val = a[target][j][lane]
                a[target][j][lane] = (val-x if reverse else val+x) % b


def subset(A, B, R, idx, factors, b):
    """One restricted convolution and both adjoints on a divisor-closed index set."""
    lanes = len(A[1])
    C, P, Q = ({u: [0]*lanes for u in idx} for _ in range(3))
    by_powerful = defaultdict(list)
    for u in idx:
        s = 1
        for p, a in factors[u]:
            if a >= 2:
                s *= p**a
        by_powerful[s].append(u//s)
    for s, sqfree in by_powerful.items():
        deg = {r: len(factors[r]) for r in sqfree}
        by_prime = defaultdict(list)
        for r in sqfree:
            assert gcd(s,r) == 1
            for p, a in factors[r]:
                assert a == 1 and r//p in deg
                by_prime[p].append((r//p,r))
        edges = [edge for group in by_prime.values() for edge in group]

        def zeros(power):
            return {r: [[0]*lanes for _ in range(power*deg[r]+1)] for r in sqfree}

        W = zeros(2)
        for r in sqfree:
            W[r][deg[r]] = R[s*r].copy()
        zeta(W, edges, b, reverse=True, adjoint=True)
        for a in divisors(factors[s]):
            c = s//a
            X, Y, H, V, T = zeros(1), zeros(1), zeros(2), zeros(1), zeros(1)
            for r in sqfree:
                X[r][deg[r]], Y[r][deg[r]] = A[a*r].copy(), B[c*r].copy()
            for values in (X,Y):
                zeta(values, edges, b)
            for r in sqfree:
                for i, xs in enumerate(X[r]):
                    for j, ys in enumerate(Y[r]):
                        for lane, (x,y,w) in enumerate(zip(xs,ys,W[r][i+j])):
                            H[r][i+j][lane] += x*y
                            V[r][i][lane] += w*y
                            T[r][j][lane] += w*x
            zeta(H, edges, b, reverse=True)
            for vec in (V,T):
                zeta(vec, edges, b, adjoint=True)
            for r in sqfree:
                for t in range(lanes):
                    C[s*r][t] = (C[s*r][t]+H[r][deg[r]][t]) % b
                    P[a*r][t] = (P[a*r][t]+V[r][deg[r]][t]) % b
                    Q[c*r][t] = (Q[c*r][t]+T[r][deg[r]][t]) % b
    return C, P, Q


def packed_rows(m, M, Z, width, f, g, r, b):
    assert 2 <= Z <= m <= M and M//Z <= m
    fac = sieve(m)
    primes = [p for p in range(2,m+1) if fac[p] == [(p,1)]]
    cut = bisect_right(primes, Z)
    H = [0]*(M+1)
    P, Q = [0]*(m+1), [0]*(m+1)
    # Explicit expansion records which terms reach a result, not a word-time step.
    visited = set()
    def regular(k, divs):
        assert k not in visited
        visited.add(k)
        for x in divs:
            y = k//x
            if x <= m and y <= m:
                H[k] = (H[k]+f[x]*g[y]) % b
                P[x] = (P[x]+r[k]*g[y]) % b
                Q[y] = (Q[y]+r[k]*f[x]) % b

    for k in smooth(M, primes[:cut]):
        ds = [1]
        rem = k
        for p in primes[:cut]:
            power = 1
            new = []
            while rem % p == 0:
                rem //= p
                power *= p
                new.extend([v*power for v in ds])
            ds.extend(new)
        assert rem == 1
        regular(k, ds)
    small_count = len(visited)
    for p in primes[cut:]:
        for u in range(1, M//(p*p)+1):
            if largest(fac[u]) > p:
                continue
            facts = fac[u]
            if largest(facts) == p:
                facts = [*facts[:-1], (p, facts[-1][1]+2)]
            else:
                facts = [*facts, (p,2)]
            regular(u*p*p, divisors(facts))
    square_count = len(visited)-small_count
    batches = 0
    for first in range(cut, len(primes), width):
        ps = primes[first:first+width]
        idx = list(smooth(M//ps[0], primes[:first+len(ps)-1]))
        assert max(idx) <= m
        batches += len(idx)
        f0, g0, fp, gp, weight = ({} for _ in range(5))
        for d in idx:
            f0[d], g0[d] = [f[d]]*len(ps), [g[d]]*len(ps)
            fp[d] = [f[d*p] if p > largest(fac[d]) and d*p <= m else 0 for p in ps]
            gp[d] = [g[d*p] if p > largest(fac[d]) and d*p <= m else 0 for p in ps]
            weight[d] = [r[d*p] if p > largest(fac[d]) and d*p <= M else 0 for p in ps]
        H1, P1, Q0 = subset(fp,g0,weight,idx,fac,b)
        H2, P0, Q1 = subset(f0,gp,weight,idx,fac,b)
        for u in idx:
            P[u] = (P[u]+sum(P0[u])) % b
            Q[u] = (Q[u]+sum(Q0[u])) % b
            for j,p in enumerate(ps):
                k = u*p
                if p <= largest(fac[u]) or k > M:
                    continue
                assert k not in visited
                visited.add(k)
                H[k] = (H1[u][j]+H2[u][j]) % b
                if k <= m:
                    P[k] = (P[k]+P1[u][j]) % b
                    Q[k] = (Q[k]+Q1[u][j]) % b
    return (H, P, Q), (small_count, square_count, len(visited)-small_count-square_count, batches)


def direct(m, M, f, g, r, b):
    H = [0]*(M+1)
    P, Q = [0]*(m+1), [0]*(m+1)
    for x in range(1,m+1):
        for y in range(1,min(M//x,m)+1):
            H[x*y] = (H[x*y]+f[x]*g[y]) % b
            P[x] = (P[x]+g[y]*r[x*y]) % b
            Q[y] = (Q[y]+f[x]*r[x*y]) % b
    return H, P, Q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(438557)
    print("input_bound,output_bound,Z,width,modulus,smooth,square,main,batch_rows,checked")
    for i,m in enumerate([*range(4,100), 128, 210, 255, 256, 257, 512, 1024, 2048, 4096, 8192]):
        for j,b in enumerate((2, 6, 998244353)):
            Z = min(m, 3+(i+2*j)%13)
            M = rng.randint(m, min(m*Z, m*(j+3)))
            width = [1, 3, 8, 17, 33][(i+j)%5]
            f, g, r = ([0]+[rng.randrange(b) for _ in range(length)] for length in (m,m,M))
            ans, audit = packed_rows(m,M,Z,width,f,g,r,b)
            assert ans == direct(m,M,f,g,r,b), (m,M,Z,width,b)
            print(*[m,M,Z,width,b,*audit,M+2*m], sep=",")

