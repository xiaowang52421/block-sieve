"""Deterministic finite checks for the accompanying manuscript. Run with python -B verify.py."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, isqrt
from random import Random

from algebra import LocalRing, check_explicit_shear, check_workspace, check_geometric_roots
from sparse_checks import check_normal_paths, check_true_thresholds, check_coded_transpose
from kernel_checks import (check_prediction, check_matrix_roots, check_label_rectangles,
                           check_degenerate_routing)
from block_checks import check_full, ceiling_label, factors, ordered_divisors

SEED = 20261226


def check_small_polynomials(rng):
    checks = 0
    for p, nu in ((2, 3), (3, 2), (5, 2)):
        radix = 3 if p == 2 else 2
        for n in (2, 3, 5, 9, 13, 16):
            q = 1
            while q * q < 16 * n:
                q *= radix
            rank = q - q // radix
            reserve = (rank + 1) // 2
            relation = [int(i % (q // radix) == 0) for i in range(rank)]
            # Here the quotient need only be free. We do not use field inversion.
            ring = LocalRing(p, nu, relation)
            root = ring.basis[1]
            assert ring.power(root, q) == ring.one
            x, y = [[rng.randrange(ring.modulus) for _ in range(n)] for _ in range(2)]

            def pack(row):
                raw = [[0] * ring.rank for _ in range(q)]
                for j, value in enumerate(row):
                    raw[j // reserve][j % reserve] = value
                return list(map(tuple, raw))

            def transform(row, sign):
                return [ring.sum(ring.mul(v, ring.power(root, sign * i * j % q))
                                 for i, v in enumerate(row)) for j in range(q)]

            fx, fy = transform(pack(x), 1), transform(pack(y), 1)
            raw = transform([ring.mul(u, v) for u, v in zip(fx, fy)], -1)
            answer = [0] * (2 * n - 1)
            for j, value in enumerate(raw):
                for i, a in enumerate(ring.scale(pow(q, -1, ring.modulus), value)):
                    if a:
                        answer[j * reserve + i] += a
            oracle = [0] * len(answer)
            for i, u in enumerate(x):
                for j, v in enumerate(y):
                    oracle[i + j] += u * v
            assert all((u - v) % ring.modulus == 0 for u, v in zip(answer, oracle))
            checks += 1
    return checks


def check_packed_transpose(rng):
    checks = 0
    for width in (1, 2, 5, 8, 13, 29):
        for b in (1, 2, 4, 8, 16, 32, 64):
            fields = [[rng.randrange(1 << width) for _ in range(b)] for _ in range(b)]
            rows = [sum(v << (j * width) for j, v in enumerate(row)) for row in fields]
            stride = 1
            while stride < b:
                low = sum(((1 << width) - 1) << (i * width)
                          for i in range(b) if (i & stride) == 0)
                shift = stride * width
                for i in range(b):
                    if i & stride:
                        continue
                    moved = ((rows[i] >> shift) ^ rows[i + stride]) & low
                    rows[i] ^= moved << shift
                    rows[i + stride] ^= moved
                stride *= 2
            assert all(row == sum(fields[j][i] << (j * width) for j in range(b))
                       for i, row in enumerate(rows))
            checks += 1
    return checks


def check_labels(rng):
    count = 0
    # Independent exact inequality for the integer oracle used in the spectral checks.
    for n in [m * m + z for m in range(20, 101) for z in (0, 1, m, 2 * m)]:
        m = isqrt(n)
        for x in (1, m, rng.randint(1, m)):
            for y in (1, n):
                k = ceiling_label(x, y, m)
                for exponent, relation in ((2 * k - 3, False), (2 * k - 1, True)):
                    lhs = x ** (2 * m) << max(0, -exponent)
                    rhs = y ** (2 * m) << max(0, exponent)
                    assert (lhs <= rhs) == relation
                count += 1
    # Emulate the fixed-precision constants and the 48-term Taylor expansion at larger H.
    for h in (8, 16, 31, 47, 61, 128, 256):
        with localcontext() as ctx:
            ctx.prec = 3 * h + 60
            scale = 1 << (6 * h)
            ln2 = Decimal(2).ln()
            inv = Decimal(int(Decimal(scale) / ln2)) / scale
            for _ in range(20):
                m = rng.randrange(1 << (h - 1), 1 << h)
                n = m * m + rng.randrange(2 * m + 1)
                for x in (1, m, n, rng.randint(1, m)):
                    k = x.bit_length() - 1
                    s = Decimal(x) / (1 << k)
                    trunc = 1 << (h // 8)
                    t = Decimal(int(s * trunc)) / trunc
                    log0 = Decimal(int(t.ln() / ln2 * scale)) / scale
                    inverse0 = Decimal(int(Decimal(scale) / t)) / scale
                    d = (s - t) * inverse0
                    rem = sum((-1) ** (j + 1) * d ** j / j for j in range(1, 49))
                    actual = Decimal(x).ln() / ln2
                    error = abs(k + log0 + rem * inv - actual)
                    assert error * m < Decimal(1) / 8
                    count += 1
    return count


def check_residue_ambiguity():
    """A finite counterexample to a mod-16 rule using only the weak [0,2] guarantee."""
    m = 200
    n = m * m
    offset = 2 * m.bit_length() * m
    samples = [((35, 18, 61), (1026, 834, 1329), -11),
               ((80, 20, 25), (1266, 866, 1073), 5)]
    for (x, y, t), (a, b, c), expected in samples:
        assert n - 8 * m < x * y * t <= n
        assert 2 ** (a - 2) <= x ** m <= 2 ** a
        assert 2 ** (b - 2) <= y ** m <= 2 ** b
        assert 2 ** (c - 2) * n ** m <= 2 ** offset * t ** m <= 2 ** c * n ** m
        assert (a % 16, b % 16, c % 16) == (2, 2, 1)
        actual = a + b + c - offset
        assert actual == expected
        assert (0 < actual) == (1 <= actual % 64 <= 6)
    return tuple(sample[2] for sample in samples)


def check_divisor_estimates():
    total = 0
    harmonic = [Fraction(0)]
    for k in range(1, 257):
        harmonic.append(harmonic[-1] + Fraction(1, k))
        assert harmonic[k] ** 5 <= k ** 3
        if k >= 3:
            assert 3 ** 5 * k ** 3 >= 5 ** 5
        assert k ** 4 <= comb(k + 14, 15)
    for m in (17, 34, 63, 103, 215):
        tau = [0] + [len(ordered_divisors(factors(i))) for i in range(1, m + 1)]
        for v in range(1, (m + 1) ** 2):
            ds = ordered_divisors(factors(v))
            small = [d for d in ds if d <= m]
            assert 2 * len(small) >= len(ds)
            inverse_sum = Fraction(1)
            for _, exponent in factors(v):
                inverse_sum *= harmonic[exponent + 1]
            assert inverse_sum ** 5 <= len(ds) ** 3
            assert len(ds) ** 13 <= (32 * sum(tau[d] ** 4 for d in small)) ** 5
            total += 1
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run without -O. This test suite uses assertions.")
    rng = Random(SEED)
    print("seed", SEED)
    for p in (2, 3, 5, 7, 13):
        for nu in range(1, 7):
            check_explicit_shear(p, nu)
    print("explicit shear certificates", 30)
    ring13 = LocalRing(13, 2, [1, 1, 1, 1])
    ring2 = LocalRing(2, 2, [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0])
    ring_mod2 = LocalRing(2, 1, ring2.low)
    x = ring_mod2.basis[1]
    assert ring_mod2.power(x, 4095) == ring_mod2.one
    assert all(ring_mod2.power(x, 4095 // p) != ring_mod2.one for p in (3, 5, 7, 13))
    root13, root2 = (check_geometric_roots(r) for r in (ring13, ring2))
    print("CRT Fourier phases and orthogonality", 2 * 35 ** 2, 2 * 35)
    for q in (5, 7):
        for _ in range(8):
            check_workspace(ring13, q, rng)
    print("Newton and occupied workspace", 16)
    print("small polynomial products", check_small_polynomials(rng))
    print("packed transposes", check_packed_transpose(rng))
    print("label checks", check_labels(rng))
    print("mod-16 ambiguity under weak rounding", check_residue_ambiguity())
    print("normal paths (pre, post, surviving)", check_normal_paths(rng))
    print("exact threshold tests (multiscale, dense)", check_true_thresholds(rng))
    print("coded forward/adjoint pairs", check_coded_transpose(rng))
    print("elementary divisor checks", check_divisor_estimates())
    cases = [(35, 0, 2), (35, 1, 3), (35, 35, 7), (35, 70, 11),
             (70, 0, 4), (70, 70, 9), (70, 140, 16),
             (105, 0, 5), (105, 210, 17)]
    totals = Counter()
    for m, delta, cap in cases:
        n = m * m + delta
        source_modulus = 676 if m == 105 else 169
        seed = SEED + n
        rows, splits, rejected, signatures = check_full(
            n, cap, Random(seed), ring13, root13, source_modulus, m)
        if m == 105:
            mod4, more_splits, more_rejected, _ = check_full(
                n, cap, Random(seed), ring2, root2, source_modulus, m)
            assert (splits, rejected) == (more_splits, more_rejected)
            for (a, expected), (b, expected2) in zip(rows, mod4):
                # 169 is congruent to 1 modulo 4.
                assert a + 169 * ((b - a) % 4) == expected == expected2
            totals["crt"] += len(rows)
        print(f"n={n} b={source_modulus} outputs={len(rows)} splits={splits} "
              f"rejected_carries={rejected} max_weight_segments={signatures}")
        totals["outputs"] += len(rows)
        totals["splits"] += splits
        totals["rejected_carries"] += rejected
    assert min(totals.values()) > 0
    print("original totals", dict(totals))
    shifted = Counter()
    for m, delta, factor in ((70, 0, 2), (70, 140, 2), (140, 0, 4), (140, 280, 2)):
        n = m * m + delta
        s = (m + factor - 1) // factor
        rows, cuts, rejected, _ = check_full(n, 11, Random(SEED + n), ring13, root13, 169, s)
        width = (8 * n + s - 1) // s
        assert width > 8 * m and width * s <= 9 * n
        print(f"rescaled n={n} m={m} S={s} W={width} outputs={len(rows)}")
        shifted["outputs"] += len(rows)
        shifted["splits"] += cuts
        shifted["rejected_carries"] += rejected
    print("rescaled totals", dict(shifted))
    for h in (1, 2, 3, 16, 17, 63, 257, 65535, 10 ** 8):
        for j in (2, 3, 4, 5, 7, 11, 13):
            shift = (h.bit_length() - 1) // (2 * j)
            assert (1 << shift) ** (2 * j) <= h < (2 << shift) ** (2 * j)
    print("dyadic exponent bounds", 63)
    print("local spectral repair coordinates", sum(check_prediction(rng, p, nu)
                                                for p in (2, 3) for nu in range(1, 5)))
    print("matrix-root coordinates", check_matrix_roots(rng))
    print("label rectangle entries", check_label_rectangles())
    print("degenerate direction tests", check_degenerate_routing(rng))
    print("PASS")


if __name__ == "__main__":
    main()
