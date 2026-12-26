"""Independent sparse rank checks of the five-slice Koszul calculation.
Python 3.10+.  No third party packages.  Works in characteristic 2 and 257.
"""
from itertools import combinations
from math import isqrt
from random import Random


class Scalars:
    def __init__(self, char):
        assert char in (2, 257)
        self.char = char
        self.size = 256 if char == 2 else 257
        self.mul = [[self.product(a, b) for b in range(self.size)] for a in range(self.size)]
        # Verify the chosen degree-eight polynomial gives a field.
        self.inv = [0] + [self.mul[a].index(1) for a in range(1, self.size)]

    def product(self, a, b):
        if self.char != 2:
            return a * b % self.char
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a >= 256:
                a ^= 0x11D
        return out

    def sub(self, a, b):
        return a ^ b if self.char == 2 else (a-b) % self.char

    def signed(self, v):
        return v & 1 if self.char == 2 else v % self.char

    def rank(self, columns):
        pivots = {}
        for data in columns:
            col = {i: x for i, x in data.items() if x}
            while col:
                i = max(col)
                a = col[i]
                if i not in pivots:
                    by = self.mul[self.inv[a]]
                    pivots[i] = {j: by[b] for j, b in col.items()}
                    break
                by = self.mul[a]
                for j, b in pivots[i].items():
                    val = self.sub(col.get(j, 0), by[b])
                    if val:
                        col[j] = val
                    else:
                        col.pop(j, None)
        return len(pivots)


def endpoints(n):
    m = isqrt(n)
    return sorted({*range(1, m+1)} | {n//j for j in range(1, m+1)})


def direct(n):
    # Full finite differences in the original prefix coordinates.
    D = endpoints(n)
    r = 0
    while (r+1)**3 <= n:
        r += 1
    idx = range(r, len(D)-r)

    def coeff(i, j, t):
        return sum((-1)**(a+b)*(D[i+a]*D[j+b]*t <= n)
                   for a in (0,1) for b in (0,1))

    def mat(t):
        return [{i-r: v for i in idx if (v := coeff(i, j, t))} for j in idx]

    mats = [mat(1), mat(2)]
    # For all central outputs, these mixed coefficients must vanish.
    for i in idx:
        assert D[i]*D[r]**2 > n
    leading = 0
    for t, M in enumerate(mats, 1):
        for y in endpoints(n//t):
            x = n//(t*y)
            i, j = D.index(x), D.index(y)
            if i != j and i in idx and j in idx:
                assert max(M[j-r]) == i-r and M[j-r][i-r] == 1
                leading += 1
    return D, r, mats, leading


def koszul(mats, field):
    # Build the actual exterior-power map, without using a Schur complement.
    size = len(mats[0])
    pairs = list(combinations(range(5), 2))
    triples = list(combinations(range(5), 3))
    for J in pairs:
        for j in range(size):
            col = {}
            for h in range(5):
                if h in J:
                    continue
                key = tuple(sorted((*J, h)))
                start = triples.index(key)*size
                parity = key.index(h) % 2
                for i, v in mats[h][j].items():
                    col[start+i] = field.sub(0, v) if parity else v
            yield col


def check(n, data, field, rng):
    D, r, M, lead = data
    N = len(D)-2*r
    assert 0 < N <= field.size
    x = rng.sample(range(field.size), N)
    x2 = [field.mul[i][i] for i in x]
    diag = [[{i: v} for i, v in enumerate(xs)] for xs in ([1]*N, x, x2)]
    A = [[{i: field.signed(v) for i, v in c.items()} for c in mat] for mat in M]
    K = []
    for mat in A:
        for j, c in enumerate(mat):
            K.append({h*N+i: field.mul[v][field.sub(xs[i], xs[j])]
                      for h, xs in enumerate((x, x2)) for i, v in c.items()})
    rk = field.rank(K)
    # The full log-Hessian map is two copies, after swapping the variable groups.
    total = 2*field.rank(koszul(diag+A, field))
    assert rk >= lead >= len(D)+len(endpoints(n//2))-8*r-2
    assert total >= 12*N+4*rk
    return [n, field.char, len(D), N, lead, rk, total, (total+5)//6]


if __name__ == "__main__":
    rng = Random(62025)
    fields = [Scalars(2), Scalars(257)]
    print("n,characteristic,d,central,pivots,rank_K,rank_full,addition_lower")
    samples = [*range(25, 121), 121, 124, 125, 126, 255, 256, 257,
               511, 512, 720, 999, 1000, 1001, 2000, 4096, 5040, 8100,
               10000, 12345, 14400, 16384]
    for n in samples:
        data = direct(n)
        for field in fields:
            print(*check(n, data, field, rng), sep=",")

