"""Exact arithmetic for the finite checks. Requires only the Python standard library."""
from functools import lru_cache



class LocalRing:
    """(Z/p^nu)[t]/f for the monic irreducible reductions used in these tests."""

    def __init__(self, p, nu, coefficients):
        self.p = p
        self.nu = nu
        self.modulus = p ** nu
        self.low = tuple(coefficients)
        self.rank = len(self.low)
        self.zero = (0,) * self.rank
        self.basis = tuple(tuple(int(i == j) for i in range(self.rank))
                           for j in range(self.rank))
        self.one = self.basis[0]

    def scalar(self, a):
        return (a % self.modulus,) + (0,) * (self.rank - 1)

    def scale(self, a, x):
        return tuple((a * v) % self.modulus for v in x)

    def add(self, x, y):
        return tuple((a + b) % self.modulus for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple((a - b) % self.modulus for a, b in zip(x, y))

    def sum(self, entries):
        acc = [0] * self.rank
        for x in entries:
            for i, v in enumerate(x):
                acc[i] += v
        return tuple(a % self.modulus for a in acc)

    @lru_cache(maxsize=32768)
    def mul(self, x, y):
        d = self.rank
        result = [0] * (2 * d - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                result[i + j] += a * b
        for i in range(2 * d - 2, d - 1, -1):
            for j, c in enumerate(self.low):
                result[i - d + j] -= c * result[i]
        return tuple(a % self.modulus for a in result[:d])

    def power(self, x, k):
        assert k >= 0
        a = self.one
        while k:
            if k & 1:
                a = self.mul(a, x)
            x = self.mul(x, x)
            k //= 2
        return a

    def unit(self, x):
        return any(a % self.p for a in x)

    @lru_cache(maxsize=4096)
    def inverse(self, x):
        assert self.unit(x)
        exponent = (self.p ** self.rank - 1) * self.p ** (self.nu - 1)
        y = self.power(x, exponent - 1)
        assert self.mul(x, y) == self.one
        return y

    def primitive(self, order):
        assert (self.p ** self.rank - 1) % order == 0
        power = (self.p ** self.rank - 1) // order * self.p ** (self.nu - 1)
        for index in range(1, self.p ** self.rank):
            v = tuple((index // (self.p ** j)) % self.p for j in range(self.rank))
            y = self.power(v, power)
            if all(self.unit(self.sub(self.power(y, i), self.one)) for i in range(1, order)):
                assert self.power(y, order) == self.one
                return y
        raise AssertionError("The specified root does not exist in the test ring")

    @lru_cache(maxsize=16384)
    def columns(self, x):
        return tuple(self.mul(x, e) for e in self.basis)

    def adjoint_mul(self, x, v):
        return tuple(sum(a * b for a, b in zip(col, v)) % self.modulus
                     for col in self.columns(x))

    def matmul(self, a, b):
        assert len(a[0]) == len(b)
        cols = transpose(b)
        return [[self.sum(self.mul(x, y) for x, y in zip(row, col))
                 for col in cols] for row in a]

    def product(self, *factors):
        result = factors[0]
        for matrix in factors[1:]:
            result = self.matmul(result, matrix)
        return result

    def diagonal(self, entries):
        return [[a if i == j else self.zero for j in range(len(entries))]
                for i, a in enumerate(entries)]

    def identity(self, n):
        return self.diagonal([self.one] * n)

    def matrix_inverse(self, a):
        n = len(a)
        ident = self.identity(n)
        block = [x[:] + y for x, y in zip(a, ident)]
        for j in range(n):
            i = next(i for i in range(j, n) if self.unit(block[i][j]))
            block[j], block[i] = block[i], block[j]
            inv = self.inverse(block[j][j])
            block[j] = [self.mul(inv, x) for x in block[j]]
            for i in range(n):
                if i != j:
                    factor = block[i][j]
                    block[i] = [self.sub(x, self.mul(factor, y))
                                for x, y in zip(block[i], block[j])]
        result = [row[n:] for row in block]
        assert self.matmul(a, result) == ident
        return result

    def fourier(self, root, n):
        return [[self.power(root, i * j) for j in range(n)] for i in range(n)]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def check_explicit_shear(p, nu):
    """Check every matrix in the three-position certificate, including the commutator."""
    if p == 2:
        ring = LocalRing(2, nu, [1, 0, 0, 1, 0, 0])
        t = ring.basis[1]
        zeta = ring.power(t, 3)
        assert ring.add(ring.add(zeta, ring.mul(zeta, zeta)), ring.one) == ring.zero
        d = ring.fourier(zeta, 3)
        diag = ring.diagonal([ring.one, t, ring.sub(ring.scalar(-1), t)])
        m = ring.product(ring.matrix_inverse(d), diag, d)
        a = t
    else:
        ring = LocalRing(p, nu, [0])
        h12 = [[ring.scalar(x) for x in row] for row in
               [[1, 1, 0], [1, -1, 0], [0, 0, 1]]]
        h23 = [[ring.scalar(x) for x in row] for row in
               [[1, 0, 0], [0, 1, 1], [0, 1, -1]]]
        m = ring.product(h12, ring.diagonal([ring.one, ring.scalar(-1), ring.one]), h23, h12)
        assert [row[0] for row in m] == [ring.zero, ring.scalar(2), ring.one]
        a = ring.scalar(2)
    inverse = ring.matrix_inverse
    inv = inverse(m)
    assert m[0][0] == ring.zero and ring.unit(inv[0][0])
    if p != 2:
        assert inv[0][0] == ring.inverse(ring.scalar(8))
    d = ring.diagonal([a, ring.one, ring.one])
    b = ring.product(m, d, inv)
    comm = ring.product(d, b, inverse(d), inverse(b))
    i = next(i for i in (1, 2) if ring.unit(m[i][0]))
    expected = ring.identity(3)
    scale = ring.mul(ring.sub(a, ring.one), ring.sub(ring.inverse(a), ring.one))
    for j in range(3):
        term = ring.mul(ring.mul(scale, inv[0][0]), m[j][0])
        expected[j][0] = ring.add(expected[j][0], term)
    assert comm == expected
    diag = [ring.one] * 3
    diag[i] = a
    d = ring.diagonal(diag)
    entry = ring.product(d, comm, inverse(d), inverse(comm))
    assert ring.unit(entry[i][0])
    diag[i] = ring.inverse(entry[i][0])
    d = ring.diagonal(diag)
    unit_shear = ring.product(d, entry, inverse(d))
    target = ring.identity(3)
    target[i][0] = ring.one
    assert unit_shear == target


def check_workspace(ring, q, rng):
    """Exercise the Newton decomposition, Toeplitz additions, and dirty-scratch restoration."""
    root = ring.primitive(q)
    n = 1
    while n < 2 * q:
        n *= 2
    auxiliary = ring.primitive(n)
    fourier = ring.fourier(root, q)
    h = [ring.one]
    for j in range(1, q):
        h.append(ring.mul(h[-1], ring.sub(ring.one, ring.power(root, j))))
    low = [[ring.zero for _ in range(q)] for _ in range(q)]
    for i in range(q):
        for j in range(i + 1):
            t = ring.scale((-1) ** j, ring.power(root, j * (j - 1) // 2))
            low[i][j] = ring.mul(t, ring.mul(h[i], ring.inverse(h[i - j])))
    inv_delta = ring.diagonal([ring.inverse(low[i][i]) for i in range(q)])
    assert ring.product(low, inv_delta, transpose(low)) == fourier

    def random_vec(size):
        return [tuple(rng.randrange(ring.modulus) for _ in range(ring.rank))
                for _ in range(size)]

    def toep(coeffs):
        return [[coeffs[i - j] if j <= i else ring.zero for j in range(q)]
                for i in range(q)]

    def apply(mat, source):
        return [ring.sum(ring.mul(a, b) for a, b in zip(row, source)) for row in mat]

    def update(dst, src, sign=1):
        assert len(dst) == len(src)
        return [ring.add(a, ring.scale(sign, b)) for a, b in zip(dst, src)]

    # Verify a signed update of a circulant between two arbitrary, nonzero registers.
    dft = ring.fourier(auxiliary, n)
    inverse = ring.matrix_inverse(dft)
    h = [ring.one] + random_vec(q - 1)
    circular = apply(dft, h + [ring.zero] * (n - q))

    def circ(dst, src, sign=1):
        freq = [ring.mul(a, b) for a, b in zip(circular, apply(dft, src))]
        return apply(inverse, update(apply(dft, dst), freq, sign))

    x, y, z, w = random_vec(q), random_vec(q), random_vec(n), random_vec(n)
    original_y, original_z, original_w = y, z, w

    def circ_then_crop(dst, src, scratch, sign):
        scratch = circ(scratch, src, sign)
        dst = update(dst, scratch[:q])
        scratch = circ(scratch, src, -sign)
        dst = update(dst, scratch[:q], -1)
        return dst, scratch

    padded = x + [ring.zero] * (n - q)
    z = update(z, padded)
    y, w = circ_then_crop(y, z, w, 1)
    z = update(z, padded, -1)
    y, w = circ_then_crop(y, z, w, -1)
    assert z == original_z and w == original_w
    assert y == update(original_y, apply(toep(h), x))

    f = [ring.one]
    for i in range(1, q):
        right = ring.sum(ring.mul(h[j], f[i - j]) for j in range(1, i + 1))
        f.append(ring.mul(right, ring.inverse(ring.sub(ring.power(auxiliary, i), ring.one))))
    s = toep(f)
    si = ring.matrix_inverse(s)
    diag = ring.diagonal([ring.power(auxiliary, j) for j in range(q)])
    assert ring.product(diag, s, ring.matrix_inverse(diag), si) == toep(h)

    # Three shear updates and a signed interchange should give diag(S,S^-1).
    left, right = [ring.scale(-1, value) for value in y], x
    left = update(left, apply(s, right))
    right = update(right, apply(si, left), -1)
    left = update(left, apply(s, right))
    assert left == apply(s, x) and right == apply(si, y)


def check_geometric_roots(ring):
    root5, root7 = ring.primitive(5), ring.primitive(7)
    omega = ring.mul(root5, root7)
    assert ring.power(omega, 35) == ring.one
    beta = [7 * pow(7, -1, 5), 5 * pow(5, -1, 7)]
    roots = [ring.power(omega, a) for a in beta]
    for x in range(35):
        for k in range(35):
            split = [ring.power(roots[i], (x % q) * (k % q))
                     for i, q in enumerate((5, 7))]
            assert ring.mul(*split) == ring.power(omega, x * k)
        total = ring.sum(ring.power(omega, x * k) for k in range(35))
        assert total == ring.scalar(35 if x == 0 else 0)
    return omega
