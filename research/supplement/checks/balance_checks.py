"""Reduced and symbolic-scale checks for AA. Not a proof of a time bound."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from random import Random
from packet_network import factors, divisors

stats = Counter()


def top_power(s):
    return 1 << (s-1).bit_length()


def check_weights():
    for levels in range(1, 501):
        layer = Fraction(1, 2*levels)
        weights = [Fraction(1, 8*(1 << (k//4))) for k in range(levels)]
        assert sum(weights) <= 1
        actual = [(w+layer)/2 for w in weights]
        assert sum(actual) <= 1
        assert all(w >= Fraction(1, 4*levels) for w in actual)
        stats["weight_distributions"] += 1


def check_scores(rng, adaptive):
    # Run-length encoded scores. Blocks are aligned to powers of two.
    K = 64
    for lg in (32, 42, 71, 100, 150, 230):
        G = 1 << lg
        ell = lg+lg.bit_length()+2
        for trial in range(30):
            count = 1 << rng.randint(0, 8)
            scores = [rng.choice((-1, 0, 1, 1, 1)) for _ in range(count)]
            if sum(scores) <= 0:
                scores = [1]*count
            block = G//count
            total = block*sum(scores)
            b = min(total-1, G//rng.randint(3, 70))
            unit = 16*K*K*G*G
            if adaptive:
                star = 1
                while star <= G and unit*(G//star).bit_length() > b*b*star:
                    star *= 2
                raw = unit
            else:
                raw = unit*ell
                star = top_power((raw+b*b-1)//(b*b))
            if star > G:
                assert b*b*G < raw
                stats["dense"] += 1
                continue
            hits = 0
            weight_sum = Fraction()
            d = star
            j = 0
            while d >= 2:
                weight = (Fraction(1, 8*(1 << (j//4)))+Fraction(1, 2*ell))/2
                weight_sum += weight
                level = (G//d).bit_length() if adaptive else ell
                required_square = (b*weight)**2/(16*K*K*level*d)
                kd = isqrt((required_square.numerator-1)//required_square.denominator)+1
                if d <= block:
                    actual = (block//d)*sum(w > 0 and d > K*K*level for w in scores)
                else:
                    span = d//block
                    values = (block*sum(scores[i:i+span]) for i in range(0, count, span))
                    actual = sum(v > 0 and v*v > K*K*d*level for v in values)
                hits += actual >= kd
                d //= 2
                j += 1
            assert hits > 0 and weight_sum <= 1
            stats["adaptive_multiscale" if adaptive else "nonempty_multiscale"] += 1


def check_charges():
    for m in (44, 125, 233, 317, 515, 871, 1015, 1993):
        n = m*m+m
        for v in range(n-3*m+1, n+1):
            pf = factors(v)
            kids = Counter()
            P = 1
            for j, (p, e) in enumerate(pf):
                P *= p**e
                Z = 1 << (1 << ((p.bit_length()-1).bit_length()-1))
                assert Z <= p < Z*Z
                for z in divisors(pf[j+1:]):
                    if z <= m < z*P:
                        kids[Z, z] += e+1
            for (Z, z), k in kids.items():
                assert k <= 2*sum(a for p, a in factors(v//z) if Z <= p < Z*Z)
                stats["node_children"] += k
                stats["prime_band_pairs"] += 1


def pairings(rng):
    # Verify the Frobenius pairing using monic polynomials over several
    # non-fields. No irreducibility assumption is needed for this identity.
    import numpy as np
    for modulus in (2, 4, 9, 169, 676):
        for e in range(2, 16):
            for _ in range(8):
                col = np.array([rng.randrange(modulus) for _ in range(e)], dtype=np.int64)
                X = np.zeros((e, e), dtype=np.int64)
                X[1:, :-1] = np.eye(e-1, dtype=np.int64)
                X[:, -1] = col
                powers = [np.eye(e, dtype=np.int64)]
                for j in range(1, e):
                    powers.append((X @ powers[-1]) % modulus)
                J = np.stack([p[-1] for p in powers])
                rho = sum(rng.randrange(modulus)*p for p in powers) % modulus
                assert np.all(np.diag(J[::-1]) == 1)
                assert not np.tril(J[::-1], -1).any()
                assert np.array_equal(rho.T @ J % modulus, J @ rho % modulus)
                stats["ring_pairings"] += 1


if __name__ == "__main__":
    check_weights()
    check_scores(Random(70214), False)
    check_scores(Random(70214), True)
    check_charges()
    pairings(Random(110338))
    assert stats["dense"] and stats["nonempty_multiscale"] and stats["node_children"]
    for k in sorted(stats):
        print(k, stats[k])

