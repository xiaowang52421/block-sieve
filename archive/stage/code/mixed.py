"""Base-change checks for D2--D5 and the grouped integer multiplier B6.
The ring DFT is evaluated both by a direct sum and by the chirp formula.
The small reference convolutions here are schoolbook.
"""
from collections import Counter
from itertools import product
from random import Random


def ordinary(f, g, b):
    w = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        if a:
            for j, d in enumerate(g):
                w[i+j] += a*d
    return [s % b for s in w]


def grouped_transform(data, root, side, p):
    # K=side**2, two square transforms and the diagonal between them.
    J = side
    step = pow(root, J, p)
    weights = [[pow(step, v*a, p) for v in range(J)] for a in range(J)]
    first = [[sum(weights[a][v]*data[u+J*v] for v in range(J))
              *pow(root, u*a, p) % p for u in range(J)] for a in range(J)]
    return [sum(weights[d][u]*first[a][u] for u in range(J)) % p
            for d in range(J) for a in range(J)]


def grouped_multiply(x, y):
    # K>=8*sqrt(b+1). The modulus is generally composite.
    bits = max(x.bit_length(), y.bit_length(), 1)
    J = 2
    while J**4 < 64*(bits+1):
        J *= 2
    k = J**2
    l = k//4
    modulus = (1 << k)+1
    def encode(v):
        f = [(v >> (i*l)) & ((1 << l)-1) for i in range(k)]
        return grouped_transform(f, 4, J, modulus)
    xy = [a*b % modulus for a, b in zip(encode(x), encode(y))]
    z = grouped_transform(xy, pow(4, -1, modulus), J, modulus)
    norm = pow(k, -1, modulus)
    value = carry = 0
    for i, c in enumerate(z):
        carry, v = divmod((c * norm) % modulus + carry, 1 << l)
        value += v << (l*i)
    assert carry == 0
    return value


class RingGrid:
    def __init__(self, modulus, base, j):
        self.b = modulus
        self.prime = base
        self.d = base**j
        self.e = self.d-self.d//base
        self.zero = [0]*self.e
        assert base in (2, 3, 5, 7, 11, 13) and self.b % base != 0

    def reduce(self, terms):
        d, e, b = self.d, self.e, self.b
        z = [0]*d
        for i, v in enumerate(terms):
            z[i % d] += v
        for i in range(e, d):
            for k in range(1, self.prime):
                z[i-k*(d-e)] -= z[i]
        return [x % b for x in z[:e]]

    def twist(self, v, k):
        return self.reduce([0]*(k % self.d)+v)

    def direct(self, vec, sign):
        return [[sum(c) % self.b for c in zip(
                 *(self.twist(x, sign*i*j) for j, x in enumerate(vec)))]
                for i in range(self.d)]

    def chirp(self, vec, sign):
        e, d = self.e, self.d
        stride = 2*e-1
        def polar(i):
            return sign*i*(i-1)//2
        a, b = [], []
        for i in reversed(range(d)):
            a.extend(self.twist(vec[i], -polar(i))+[0]*(e-1))
        for i in range(2*d-1):
            b.extend(self.twist([1], polar(i))+[0]*(e-1))
        z = ordinary(a, b, self.b)
        ret = []
        for i in range(d):
            lo = (i+d-1)*stride
            ret.append(self.twist(self.reduce(z[lo:lo+stride]), -polar(i)))
        assert ret == self.direct(vec, sign)
        return ret

    def line_pass(self, table, k, direction):
        for axis in range(k):
            for key in product(range(self.d), repeat=k-1):
                row = [key[:axis]+(v,)+key[axis:] for v in range(self.d)]
                cols = self.chirp([table[s] for s in row], direction)
                for ix, v in zip(row, cols):
                    table[ix] = v

    def grid_mul(self, a, b, k):
        d, e, mod = self.d, self.e, self.b
        coords = list(product(range(d), repeat=k))
        de, dd = (e+1)//2, (d+1)//2
        def address(w, i):
            return i+de*sum(v*dd**j for j, v in enumerate(w))
        def pack(v):
            mat = {w: self.zero.copy() for w in coords}
            for i, val in enumerate(v):
                high, low = divmod(i, de)
                w = tuple((high//dd**j) % dd for j in range(k))
                assert address(w, low) == i
                mat[w][low] = val
            self.line_pass(mat, k, 1)
            return mat
        va, vb = pack(a), pack(b)
        buf = {w:self.reduce(ordinary(va[w], vb[w], mod)) for w in coords}
        self.line_pass(buf, k, -1)
        weight = pow(d**k, -1, mod)
        ret = [0]*(len(a)+len(b)-1)
        for w, vec in buf.items():
            for i, x in enumerate(vec):
                h = address(w, i)
                if h < len(ret):
                    ret[h] = (ret[h] + x*weight) % mod
                else:
                    assert x == 0
        return ret


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(1039982)
    tests = Counter()
    for bits in (1, 2, 3, 7, 8, 32, 64, 127, 128, 255, 511, 712, 1023, 2048):
        cases = [(0, 0), ((1 << bits)-1, (1 << bits)-1)]
        cases += [(rng.getrandbits(bits), rng.getrandbits(bits)) for _ in range(4)]
        for x, y in cases:
            assert grouped_multiply(x, y) == x*y
            tests["B6_integer_products"] += 1
    for m in (2, 4, 8, 16, 25, 27, 35, 49, 121, 998244353):
        base = 3 if m % 2 == 0 else 2
        dims = [(1, 3), (2, 2)] if base == 3 else [(2, 3), (3, 2)]
        for j, k in dims:
            ring = RingGrid(m, base, j)
            D = ((ring.e+1)//2)*((ring.d+1)//2)**k
            for n in {1, D, D-1, D//2}:
                for typ in range(2):
                    a = [rng.randrange(m) if typ == 0 else m-1 for _ in range(n)]
                    b = [rng.randrange(m) for _ in range(D)]
                    got = ring.grid_mul(a, b, k)
                    assert got == ordinary(a, b, m)
                    tests["D4_mixed_products"] += 1
                    tests["D4_axis_DFTs"] += 3*k*ring.d**(k-1)
                    tests["D5_collected_coefficients"] += len(got)
    print("PASS integer products and mixed polynomial convolution")
    for k in sorted(tests):
        print(k, tests[k])


if __name__ == "__main__":
    run()

