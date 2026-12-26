"""Independent finite tests for M--P, deliberately with tiny thresholds.

The verifier simulates masks, paths and exact results with Python integers.
It does not implement the packed asymptotic cost of the matrix product [U].
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, gcd, lcm, prod
from random import Random

from rare_window import factors, divisors, power_part

stats = Counter()


def omega(a):
    return sum(e for _, e in factors(a))


def least(a):
    return factors(a)[0][0] if a > 1 else 10**15


def prefixes(s):
    P = 1
    yield P
    for p, e in factors(s):
        P *= p**e
        yield P


def base_prefix(s, limit):
    P = 1
    for p, e in factors(s):
        for _ in range(e):
            if P*p > limit:
                return P
            P *= p
        stats["whole_prime_axis"] += 1
    return P


def mobius(a):
    h = factors(a)
    return 0 if any(e > 1 for _, e in h) else (-1)**len(h)


def crt_probability(bound, shifts, selected):
    """Verify (25) by brute congruence search to get the initial class."""
    D = lcm(*selected)
    candidates = [x for x in range(D)
                  if all((x+i) % s == 0 for i, s in zip(shifts, selected, strict=True))]
    if not candidates:
        return Fraction(0)
    (r,) = candidates
    probability = Fraction(1, D)
    for p in range(2, bound+1):
        if least(p) != p:
            continue
        excluded = {j for j in range(p) if any(
            ((r+D*j+i)//s) % p == 0 for i, s in zip(shifts, selected, strict=True))}
        probability *= Fraction(p-len(excluded), p)
    return probability


def crt_tests():
    for bound, K in ((3, 3), (5, 2)):
        ps = [p for p in range(2, bound+1) if least(p) == p]
        universe = prod(ps)**(K+1)
        possibilities = [s for s in range(1, bound**K+1)
                         if power_part(s, bound) == s and omega(s) <= K]
        for shifts in ((0, 1), (0, 2), (0, 1, 4)):
            totals = Counter(tuple(power_part(Q+i, bound) for i in shifts)
                             for Q in range(1, universe+1))
            for selected in product(possibilities, repeat=len(shifts)):
                p = crt_probability(bound, shifts, selected)
                assert p*universe == totals[selected]
                stats["crt_events"] += 1
                stats["crt_positive"] += p > 0


def accum(controls, src, pos, tag, N, field, sign, start):
    l = N.bit_length()-1
    for j in range(start, l+1):
        tail = (N >> j)-1
        address = (src & ~tail) | (pos & tail)
        bit = ((src >> (l-1-j)) & 1) if j < l else 0
        controls[j, address] = (controls[j, address]+sign*field.encode(2*tag+bit)) & field.mask


class Field:
    def __init__(self, cap, tags):
        self.cap = cap
        self.tags = tags
        self.widths = [(cap*(2*tags+1)**j).bit_length() for j in range(cap+1)]
        self.mask = (1 << sum(self.widths))-1
        self.lookup = {}
        for j in range(cap+1):
            for seq in combinations_with_replacement(range(2, 2*tags+2), j):
                key = sum(self.encode(x) for x in seq)
                assert key <= self.mask and key not in self.lookup
                self.lookup[key] = seq

    def encode(self, d):
        base, result = 0, 0
        for j, width in enumerate(self.widths):
            result += d**j << base
            base += width
        return result


def network(records, requests, field, rng, injected=None):
    """The simulator knows source addresses only to build moments, repair
    a bypass and compare against the independent gather. Ordinary forward
    decisions use the live tag lists and the additive moments only."""
    count = len(requests)
    assert min(requests) >= 0 and max(requests) < len(records)
    l = (max(2, len(records), count)-1).bit_length()
    N = 1 << l
    perm = list(range(N))
    rng.shuffle(perm)
    origin = {perm[i]: i for i in range(count)}
    tags = [rng.randint(1, field.tags) for _ in requests]
    ctrl = defaultdict(int)
    for i, src in enumerate(requests):
        accum(ctrl, src, perm[i], tags[i], N, field, 1, 0)
    if injected is not None:
        injected(ctrl, field, perm, tags, N)
    live = defaultdict(list)
    for i in range(count):
        live[perm[i]].append((tags[i], -1))
    prev = {}
    route = {}
    inactive = set()
    answer = [None]*count
    bypass = {}
    for j in range(l+1):
        nxt = defaultdict(list)
        for pos, incoming in live.items():
            names = [a for a, _ in incoming]
            stats["live_nodes"] += 1
            if len(names) > field.cap or len(set(names)) < len(names):
                stats["capacity" if len(names) > field.cap else "duplicates"] += 1
                for tag, par in incoming:
                    old = pos
                    for h in range(j-1, -1, -1):
                        old = par
                        inactive.add((h, old, tag))
                        par = prev[h, old, tag]
                    i = origin[old]
                    assert tags[i] == tag
                    src = requests[i]
                    answer[i] = records[src]
                    bypass[i] = src
                    accum(ctrl, src, old, tag, N, field, -1, j+1)
                    stats["removed"] += 1
                    stats["downstream_edits"] += l-j
                continue
            ds = field.lookup[ctrl[j, pos]]
            assert sorted(names) == [v//2 for v in ds]
            decision = {v//2: v % 2 for v in ds}
            for tag, par in incoming:
                prev[j, pos, tag] = par
                if j < l:
                    bit = 1 << (l-1-j)
                    dest = (pos & ~bit) | (bit if decision[tag] else 0)
                    route[j, pos, tag] = dest
                    nxt[dest].append((tag, pos))
        live = nxt
    # Return the data strictly via the remaining links.
    back = {}
    for j in range(l, -1, -1):
        for h, pos, tag in prev:
            if h != j or (h, pos, tag) in inactive:
                continue
            value = records[pos] if h == l else back[h+1, route[h, pos, tag], tag]
            back[h, pos, tag] = value
            if h == 0:
                answer[origin[pos]] = value
    assert answer == [records[p] for p in requests]
    # Transpose the traffic, using separate arbitrary coefficients.
    coeffs = [rng.randrange(97) for _ in requests]
    collected = [0]*len(records)
    sums = defaultdict(int)
    for i, val in enumerate(coeffs):
        if i in bypass:
            collected[bypass[i]] += val
        else:
            sums[0, perm[i], tags[i]] += val
    for j in range(l+1):
        for h, pos, tag in prev:
            if h != j or (h, pos, tag) in inactive:
                continue
            if h == l:
                collected[pos] += sums[h, pos, tag]
            else:
                sums[h+1, route[h, pos, tag], tag] += sums[h, pos, tag]
    ref = [0]*len(records)
    for val, src in zip(coeffs, requests, strict=True):
        ref[src] += val
    assert collected == ref
    stats["forward_slots"] += count
    stats["reverse_slots"] += count
    return answer


def check_transfers(rng):
    fields = (Field(2, 2), Field(3, 5), Field(4, 9))
    for it in range(120):
        length = rng.randint(4, 240)
        records = [rng.randrange(10**8) for _ in range(length)]
        active = rng.randint(1, length)
        req = [rng.randrange(active) for _ in range(rng.randint(1, 300))]
        network(records, req, fields[it % 3], rng)
    return fields[-1]


def projected_checks():
    """Explicit matrix product behind N1--N5, with high-order repairs.
    Tiny logarithms and small moduli are used to exercise overflow.
    """
    R, G, bound, K = 3, 2, 5, 3
    words = 7
    Z0 = 2
    # W0 for this check is exactly 1-[2|z].
    for start in (8000, 15001, 21357):
        for inc in (20002, 80431, 372619):
            M = 321*start+inc
            def phase(row, col, tail):
                return M//start+(-M*G*R*row)//(start*start)+(-M*(G*col+tail))//(start*start)
            for bits in (5, 13, 29):
                mask = (1 << bits)-1
                def val(i, e):
                    return (e*i+3)**3 + e*(i+1)
                D = [d for d in range(1, bound**K+1)
                     if power_part(d, bound) == d and omega(d) <= K]
                residue = {}
                for d in D:
                    tab = [0]*d
                    for i in range(words):
                        tab[-i % d] += sum(val(i, e)*mobius(d//e) for e in divisors(factors(d)))
                    residue[d] = tab

                # Expand the left incidence matrix one nonzero at a time.
                rhs = {}
                for tail in range(G):
                    for c in (1, Z0):
                        for d in D:
                            for z0 in range(c):
                                for q0 in range(d):
                                    rhs[tail, c, d, z0, q0] = [
                                        mobius(c)*int((z0+G*col+tail) % c == 0) *
                                        residue[d][(q0+(-M*(G*col+tail))//(start*start)) % d]
                                        for col in range(R)]
                for row in range(R):
                    out = [0]*R
                    for tail in range(G):
                        for c in (1, Z0):
                            for d in D:
                                z0 = (start+G*R*row) % c
                                q0 = (M//start+(-M*G*R*row)//(start*start)) % d
                                vec = rhs[tail, c, d, z0, q0]
                                out = [(a+b) & mask for a, b in zip(out, vec, strict=True)]
                    for col in range(R):
                        tail = 1-start % 2
                        z = start+G*(row*R+col)+tail
                        Q = phase(row, col, tail)
                        assert -8 <= Q-M//z <= 0
                        direct = 0
                        for i in range(words):
                            small = power_part(Q+i, bound)
                            if omega(small) <= K:
                                direct += val(i, small)
                            else:
                                stats["large_repairs"] += 1
                                for e in divisors(factors(small)):
                                    if omega(e) <= K:
                                        cutoff = K-omega(e)
                                        count = len(factors(small//e))
                                        correction = sum((-1)**j*comb(count, j) for j in range(cutoff+1))
                                        out[col] -= val(i, e)*correction
                        assert out[col] & mask == direct & mask
                        stats["biperiodic_entries"] += 1


def row_dp(n, W, A, B, K, cap, field, rng):
    """Exact row recurrence, sending each base packet and prime-power packet
    through the live tagged network. Padding is never assumed to be real."""
    f = [0]+[rng.randrange(97) for _ in range(A)]
    start = {}
    rows = {}
    lo = n-W
    # Use all rows, including extras. A deliberately small padding width
    # is sufficient to contain the true window in this reference.
    for z in range(A, 0, -1):
        Q = lo//z-rng.randrange(0, 4)
        start[z] = Q
        delta = n//z-Q+1+rng.randrange(0, 3)
        L = 1 << (A//z).bit_length()
        rows[z] = [{} for _ in range(delta)]
        V = {}
        for P in range(1, L+1):
            ds = divisors(factors(P))
            if len(ds) > cap:
                continue
            out = {}
            for d in ds:
                if d == P:
                    out[d] = f[z*d] if z*d <= A else 0
                else:
                    p = least(P//d)
                    out[d] = V[P//p][d]
            V[P] = out
        # Source slot keys are independent of actual q except for the
        # start of a contiguous copy from the child row.
        source = {}
        for P, vector in V.items():
            source[0, P] = vector
        for d in range(2, L+1):
            if len(factors(d)) != 1:
                continue
            for j in range((delta+d-1)//d):
                child = z*d
                item = {}
                if child <= A and least(d) < least(z):
                    pos = (Q+d-1)//d+j-start[child]
                    if 0 <= pos < len(rows[child]):
                        item = rows[child][pos]
                source[d, j] = item
        address = {key: i for i, key in enumerate(source)}
        req = []
        tasks = []
        for i in range(delta):
            q = Q+i
            if not lo < z*q <= n:
                continue
            s = power_part(q, B)
            if omega(s) > K or len(divisors(factors(s))) > cap:
                stats["long_records"] += 1
                continue
            P0 = base_prefix(s, L)
            if P0 not in set(prefixes(s)):
                stats["partial_base_power"] += 1
            req.append(address[0, P0])
            choices = []
            for p, power in factors(s):
                for r in range(1, power+1):
                    d = p**r
                    if d <= L:
                        req.append(address[d, i//d])
                        choices.append(d)
            tasks.append((i, s, P0, choices))
        if not req:
            continue
        returned = iter(network(list(source.values()), req, field, rng))
        for i, s, P0, choices in tasks:
            source_base = next(returned)
            sub = {d: next(returned) for d in choices}
            P = 1
            node = rows[z][i]
            node[1] = {1: source_base[1]}
            for p, exponent in factors(s):
                if p >= least(z):
                    break
                old = P
                P *= p**exponent
                ds = divisors(factors(P))
                if P <= L:
                    node[P] = {d: source_base[d] for d in ds}
                else:
                    result = dict(node[old])
                    for j in range(1, exponent+1):
                        d = p**j
                        if z*d <= A:
                            childpart = sub[d][old]
                            stats["prime_power_transfers"] += 1
                        else:
                            childpart = {k: 0 for k in node[old]}
                        for k, val in childpart.items():
                            result[d*k] = val
                    node[P] = result
                    stats["dp_crossing"] += 1
                assert node[P] == {k: f[z*k] if z*k <= A else 0 for k in ds}
                stats["checked_coefficients"] += len(ds)
        assert next(returned, None) is None
    stats["dp_instances"] += 1


if __name__ == "__main__":
    rng = Random(191248)
    crt_tests()
    projected_checks()
    field = check_transfers(rng)
    for j in range(21):
        m = 30+3*j
        row_dp(m*m+j, m*(j % 3+1), m*4//5, 13+j % 3, 5+j % 7,
               15+j, field, rng)
    for k in ("large_repairs", "capacity", "duplicates", "downstream_edits",
              "partial_base_power", "dp_crossing", "prime_power_transfers"):
        assert stats[k] > 0
    for k, v in sorted(stats.items()):
        print(k, v)


