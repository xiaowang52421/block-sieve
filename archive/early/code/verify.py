"""Finite checks for the block-sieve convolution research note, Python 3.10+.

Run with Python's default flags. All thresholds use integer arithmetic.
The schoolbook product checks coefficient identities only. This is not
an implementation of the asymptotic polynomial multiplication theorem.
"""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt, prod
from random import Random


def endpoints(n):
    r = isqrt(n)
    return sorted(set(range(1, r + 1)) | {n // k for k in range(1, r + 1)})


def prefix(xs, data, p):
    s = 0
    result = {0: 0}
    for a in xs:
        s = (s + data[a]) % p
        result[a] = s
    return result


def conv(A, B, p):
    out = defaultdict(int)
    for i, a in A.items():
        for j, b in B.items():
            out[i + j] = (out[i + j] + a * b) % p
    return out


def factor(m):
    factors = []
    q = 2
    while q * q <= m:
        if m % q == 0:
            e = 0
            while m % q == 0:
                e += 1
                m //= q
            factors.append((q, e))
        q += 1
    if m > 1:
        factors.append((m, 1))
    return factors


def divisor_system(v):
    # Mixed radix index, reconstructed divisor, and carry-detection colour.
    fac = factor(v)
    P = [1]
    for _, e in fac:
        P.append(P[-1] * (e + 1))
    r = len(fac) + 1
    digits = [range(e + 1) for _, e in fac]
    records = []
    for a in product(*digits):
        i = sum(e * b for e, b in zip(a, P))
        z = prod(q ** j for (q, _), j in zip(fac, a))
        c = sum(i // b for b in P[1:]) % r
        records.append((i, z, c))
    assert len(records) == P[-1] == len({x for x, _, _ in records})
    return r, records


def local_products(v, f, g, bins, p):
    # Each ordinary product stores the mixed-radix index as its high digit.
    r, rows = divisor_system(v)
    A, B = ({}, {}), ({}, {})
    for i, z, c in rows:
        if z in bins:
            b = bins[z] % 2
            A[b][2 * r * i + c] = f[z]
            B[b][2 * r * i + c] = g[z]
    out = defaultdict(int)
    for a, b in product(range(2), repeat=2):
        C = conv(A[a], B[b], p)
        for i, q, c in rows:
            j = 2 * r * i + c
            out[q, (a + b) % 2] += C[j] + C[j + r]
    return out, [q for _, q, _ in rows]


def ceil_log(u, R):
    # ceil(R * log_2(u)), also correct for u=1 and powers of 2.
    return (u ** R - 1).bit_length()


def bucket_convolution(n, f, g, R, p):
    """Return all required H(n//t) with S=R/log(2) in the paper's notation."""
    D = endpoints(n)
    m = isqrt(n)
    F, G = prefix(D, f, p), prefix(D, g, p)
    bins = {i: ceil_log(i, R) for i in range(1, m+1)}
    nR = n ** R
    threshold = {t: (nR // t ** R).bit_length() - 1 for t in range(1, m+1)}
    A, B = defaultdict(int), defaultdict(int)
    for i, k in bins.items():
        A[k] += f[i]
        B[k] += g[i]
    C = conv(A, B, p)
    small = [0] * (m + 1)
    for i in range(1, m + 1):
        for j in range(1, m // i + 1):
            small[i * j] += f[i] * g[j]
    for k in range(1, m+1):
        small[k] = (small[k] + small[k-1]) % p
    H = {}
    for t in D:
        if n // t <= m:
            H[t] = small[n // t]
            continue
        H[t] = sum(c for k, c in C.items() if k <= threshold[t])
        for j in range(1, (n // (m+1)) // t + 1):
            w = n // (j*t)
            H[t] += g[j] * (F[w] - F[m]) + f[j] * (G[w] - G[m])
    # v > n * 2^(-2/R) for any missed term.
    v = n
    while v >= 1 and 4 * v ** R > nR:
        records, divs = local_products(v, f, g, bins, p)
        for q in divs:
            t = v // q
            if n // t <= m:
                continue
            lo = ceil_log(q, R)
            for w in range(2):
                s = lo + ((w - lo) % 2)
                if s > threshold[t]:
                    H[t] += records[q, w]
        v -= 1
    return {t: h % p for t, h in H.items()}


def direct(n, f, g, p):
    D = endpoints(n)
    G = prefix(D, g, p)
    return {t: sum(f[x] * G[n // (x*t)] for x in D) % p for t in D}


def check_algebra(n):
    D = endpoints(n)
    d = len(D)
    assert n <= d*d and [n // x for x in D] == D[::-1]
    top = {i: n // (n // i) for i in range(1, n+1)}
    for x, u in top.items():
        for y in range(1, n // x + 1):
            assert n // (x*y) == n // (u*top[y])
    levels = []
    for i in range(1, d+1):
        k = 0
        while i * (1 << k) < d:
            k += 1
        levels.append(1 + 2*k)
    assert sum(levels) <= 5*d
    delay = dict(zip(D, levels))
    for t in D:
        for y in D:
            x = n // (t*y)
            if x > 0:
                assert 2 * y * (y+1) <= 1 << (delay[t] + delay[x])


def check_maximal(n):
    D = endpoints(n)
    support = {w for w in product(D, repeat=3) if prod(w) <= n}
    corners = set()
    for w in support:
        if all(prod(w) + prod(w)//s > n for s in w):
            corners.add(w)
    boxes = Counter()
    tops = set()
    for k in range(3):
        for a, b in product(D, repeat=2):
            row = [a, b]
            row.insert(k, 1)
            lo = max(z + (j < k) for j, z in enumerate(row) if j != k)
            hi = n // (a*b)
            if hi < lo:
                continue
            row[k] = hi
            assert hi in D and tuple(row) not in tops
            tops.add(tuple(row))
            for z in D:
                if lo <= z <= hi:
                    row[k] = z
                    boxes[tuple(row)] += 1
    assert tops == corners
    assert boxes == Counter(support)


def check_carries(v):
    r, rows = divisor_system(v)
    decode = {i: (q, c) for i, q, c in rows}
    for (i, x, a), (j, y, b) in product(rows, repeat=2):
        ok = i+j in decode and (a+b) % r == decode[i+j][1]
        assert ok == (v % (x*y) == 0)
        if ok:
            assert x*y == decode[i+j][0]


def check_rounded_pairs(n, R):
    m = isqrt(n)
    bins = [0] + [ceil_log(i, R) for i in range(1, m+1)]
    miss, hit = 0, 0
    for x, y in product(range(1, m+1), repeat=2):
        k = bins[x] + bins[y]
        lo = ceil_log(x*y, R)
        assert k in (lo, lo+1)
        for t in range(1, min(n // (x*y), n // (m+1)) + 1):
            v = x*y*t
            if (1 << k) * t**R > n**R:
                assert 4 * v**R > n**R
                miss += 1
            else:
                hit += 1
    return miss, hit


def check_border(n, scales):
    # Use log base 2 for exact integer tests. The proof uses natural logs.
    # Each level is obtained from its predecessor by doubling.
    D = endpoints(n)
    base = {x: ceil_log(x, 1) for x in D}
    third = {t: -(n // t).bit_length() + 1 for t in D}
    prev = {(x, y, t): base[x] + base[y] + third[t] for x, y, t in product(D, repeat=3)}
    T = {w: int(v <= 0) for w, v in prev.items()}
    neg = pos = zero = 0
    for level in range(1, scales+1):
        R = 1 << level
        P = 4 * R * (scales+1-level)
        top = {x: ceil_log(x, R) for x in D}
        low = {t: 1 - ((n**R)//(t**R)).bit_length() for t in D}
        labels = {}
        for w, last in prev.items():
            x, y, t = w
            bins = top[x], top[y], low[t]
            a = sum(bins)
            h = sum(v % 2 for v in bins)
            assert 2*last == a+h
            key = prod(w), tuple(v % 3 for v in bins)
            assert labels.setdefault(key, a) == a
            constant = 0
            for q in range(1-h, 1):
                if (a-q) % P == 0:
                    if a < q:
                        neg += 1
                        # Remove the entire negative-power coefficient.
                        u = (prod(w) ** R) << (-a)
                        assert u <= n**R < 8*u
                    elif a > q:
                        pos += 1
                    else:
                        constant += 1
                        zero += 1
            assert constant == (a <= 0) - (last <= 0)
            T[w] += constant
            prev[w] = a
    for w, a in prev.items():
        if prod(w) <= n and a > 0:
            assert (prod(w)**(1 << scales)) * 4 > n**(1 << scales)
            T[w] += 1
        assert T[w] == (prod(w) <= n)
    return neg, zero, pos


def rank_mod(A, p):
    M = [list(row) for row in A]
    u = 0
    for j in range(len(M[0])):
        pos = next((i for i in range(u, len(M)) if M[i][j] % p), None)
        if pos is None:
            continue
        M[u], M[pos] = M[pos], M[u]
        s = pow(M[u][j], -1, p)
        for i in range(u+1, len(M)):
            t = M[i][j] * s % p
            M[i] = [(a - t*b) % p for a, b in zip(M[i], M[u])]
        u += 1
    return u


def multiply(A, B, p):
    columns = list(zip(*B))
    return [[sum(a*b for a, b in zip(row, col)) % p for col in columns] for row in A]


def matrix_difference(A, B, p):
    return [[(u-v) % p for u, v in zip(a, b)] for a, b in zip(A, B)]


def check_shifts(k, p):
    I = [[int(i == j) for j in range(k)] for i in range(k)]
    R = [[int(j == i or j+1 == i) for j in range(k)] for i in range(k)]
    # The last coordinate distinguishes R^{k-1}e_0 from its predecessors.
    last = [[int(i == 0)] for i in range(k)]
    for _ in range(k):
        last = multiply(R, last, p)
    R0 = [row[:-1] + [(row[-1] - last[i][0]) % p] for i, row in enumerate(R)]
    assert rank_mod(matrix_difference(R, R0, p), p) == 1
    A, B = I, I
    for w in range(1, 2*k+2):
        A, B = multiply(A, R, p), multiply(B, R0, p)
        assert rank_mod(matrix_difference(A, B, p), p) <= w
        if w >= k:
            assert not any(map(any, B))
    # A chain with a branch computing the same scalar on all time diagonals.
    assert all(A[i][j] == (i == j) for j in range(k) for i in range(j+1))


def check_locality(n, B):
    m = isqrt(n)
    assert B <= m
    # Integer cube root by bisection.
    lo, hi = 0, n+1
    while lo+1 < hi:
        i = (lo+hi)//2
        if i**3 <= n*B:
            lo = i
        else:
            hi = i
    T = lo//8
    X = T//(8*B)
    assert X >= 1 and 2*T < m and 2*X < m
    for start in (T, T + T//3, 2*T-B):
        pivots = set()
        for t in range(start, start+B):
            for x in range(X, 2*X):
                q = n//(x*t)
                assert q > n//(x*(t+1)) and q not in pivots
                pivots.add(q)
        assert len(pivots) == X*B


def run():
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active.")
    rng = Random(20261224)
    primes = (2, 3, 17, 998244353)
    for p in primes:
        for k in range(1, 16):
            check_shifts(k, p)
    for B in (1, 3, 17, 37, 132):
        for n in (10**10, 10**11+129, 10**12+39):
            check_locality(n, B)
    totals = [0, 0, 0]
    for n in [*range(1, 32), 48, 64, 96, 120, 143, 180, 256, 384, 512, 720, 1024]:
        totals = [x+y for x, y in zip(totals, check_border(n, 4))]
    assert min(totals) > 0
    print(f"PASS: Laurent terms (negative, zero, positive) = {totals}")
    print("PASS: time shifts over four fields, plus 15 locality tests")
    trials, miss, hit = 0, 0, 0
    for v in range(1, 2501):
        check_carries(v)
    for n in range(1, 513):
        check_algebra(n)
        if n <= 160:
            check_maximal(n)
    for n in [*range(1, 181), 255, 256, 257, 360, 511, 512, 513, 840, 1009, 1296, 2025, 4096]:
        D = endpoints(n)
        scales = {1, 3, isqrt(n)+1, 2*isqrt(n)+3}
        for R in sorted(scales):
            a, b = check_rounded_pairs(n, R)
            miss += a
            hit += b
            for p in primes:
                f = {i: rng.randrange(p) for i in D}
                g = {i: rng.randrange(p) for i in D}
                assert bucket_convolution(n, f, g, R, p) == direct(n, f, g, p), (n, R, p)
                trials += 1
    print("PASS: quotient and delay checks for 1 <= n <= 512")
    print("PASS: maximal boxes for 1 <= n <= 160, carry test for 1 <= v <= 2500")
    print(f"PASS: {trials} full modular comparisons, {miss} missed and {hit} included triples")


if __name__ == "__main__":
    run()

