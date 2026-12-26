"""Small exact checks of the periodic product and the packed descriptors in H1--H6.

This reference uses ordinary integer dot products. Neither the fast rectangular
product nor linear word time is claimed for the Python program.
"""
from collections import Counter
from itertools import combinations_with_replacement, combinations
from math import isqrt, prod
from random import Random


def primes_upto(y):
    primes = []
    for d in range(2, y+1):
        if all(d % p for p in primes if p*p <= d):
            primes.append(d)
    return primes


def reference(x):
    ans = {}
    rem = x
    d = 2
    while d*d <= rem:
        while rem % d == 0:
            rem //= d
            ans[d] = ans.get(d, 0)+1
        d += 1
    if rem > 1:
        ans[rem] = 1
    return ans


def periodic_product(start, width, curves, slots, stats):
    """Multiply [r=(start+iQ) mod d] by curves[d][r+j]."""
    Q = isqrt(width-1)+1
    flat = [(d, r) for d in curves for r in range(d)]
    right = [[curves[d][(r+j) % d] for j in range(Q)] for d, r in flat]
    mask = (1 << slots)-1
    result = []
    for i in range(Q):
        locations = [h for h, (d, r) in enumerate(flat) if (start+i*Q) % d == r]
        output = [sum(right[h][j] for h in locations) & mask for j in range(Q)]
        result.extend(output)
    check = [sum(v[q % d] for d, v in curves.items()) & mask
             for q in range(start, start+width)]
    assert result[:width] == check
    stats["matrix_entries"] += width
    return check


def ordered_groups(Pbits):
    px = primes_upto(1 << Pbits)
    groups = []
    while Pbits:
        low = Pbits//2
        groups.append([p for p in px if (1 << low) < p <= (1 << Pbits)])
        Pbits = low
    return groups


class SmallCode:
    def __init__(self, groups, caps, highbits, repeat):
        self.capacity = caps
        self.groups = groups
        self.width = 0
        self.codes = {}
        self.lookup = []
        guard = (highbits+1).bit_length()+1
        for group, cap in zip(groups, caps):
            offset = self.width
            offsets = []
            for j in range(cap+1):
                offsets.append(self.width-offset)
                self.width += guard+j*max((p.bit_length() for p in group), default=1)
            for p in group:
                self.codes[p] = sum(p**j << k for j, k in enumerate(offsets)) << offset
            table = {}
            generate = combinations_with_replacement if repeat else combinations
            for size in range(cap+1):
                for key in generate(group, size):
                    value = sum(self.codes[p] >> offset for p in key)
                    assert value not in table
                    table[value] = key
            self.lookup.append((offset, (1 << (self.width-offset))-1, table))

    def unpack(self, word):
        out = []
        for shift, mask, table in self.lookup:
            out.extend(table[(word >> shift) & mask])
        return Counter(out)


def labels(start, width, Pbits, rotate, repeat, stats):
    stop = start+width
    groups = ordered_groups(Pbits)
    cap = [1+(i+rotate) % 3 for i in range(len(groups))]
    P = 1 << Pbits
    codes = SmallCode(groups, cap, stop.bit_length(), repeat)
    periods = {}
    powers = {}
    for p, w in codes.codes.items():
        d = p
        a = 0
        while d <= P:
            a += 1
            periods[d] = [w]+[0]*(d-1)
            d *= p
            if not repeat:
                break
        powers[p] = (d, a)
    values = periodic_product(start, width, periods, codes.width, stats)
    # The reference decodes every slot to compare it. The algorithm only
    # needs to access individual slots for the exceptional positions.
    escaped = [dict() for _ in range(width)]
    def detach(p, v):
        pos = v-start
        if p in escaped[pos]:
            stats["duplicate_probes"] += 1
            return
        power, saved = powers[p]
        x, e = v, 0
        while x % p == 0:
            e += 1
            x //= p
        assert e > 0
        values[pos] -= codes.codes[p]*min(e, saved)
        escaped[pos][p] = e
        assert values[pos] >= 0

    for p, (d, _) in powers.items():
        for v in range(start+(-start) % d, stop, d):
            detach(p, v)
            stats["extra_powers"] += 1
    for group, k in zip(groups, cap):
        generate = combinations_with_replacement if repeat else combinations
        # Witnesses are enumerated with multiplicities in the short variant.
        for witness in generate(group, k+1):
            d = prod(witness)
            for v in range(start+(-start) % d, stop, d):
                stats["witness_hits"] += 1
                for p in set(witness):
                    detach(p, v)
    ans = []
    for i, code in enumerate(values):
        ordinary = codes.unpack(code)
        assert not set(ordinary).intersection(escaped[i])
        ordinary.update(escaped[i])
        if not repeat:
            rem = (start+i)//prod(p**a for p, a in ordinary.items())
            for p in primes_upto(isqrt(stop)):
                if p > P:
                    while rem % p == 0:
                        rem //= p
                        ordinary[p] += 1
            if rem > 1:
                assert rem > P
                ordinary[rem] = 1
        ans.append(ordinary)
    return ans


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(260851)
    stats = Counter()
    for _ in range(35):
        start = rng.randrange(1, 10**10)
        width = rng.randrange(2, 300)
        bits = rng.randrange(2, 120)
        curves = {d:[rng.getrandbits(bits) for _ in range(d)]
                  for d in range(2, rng.randrange(3, 23))}
        periodic_product(start, width, curves, bits, stats)
    for Pbits in range(2, 6):
        for rotate in range(3):
            for start in (1, 97, 2047, 30001, 100009, 998871, 4999965):
                width = rng.randrange(100, 235)
                ref = [reference(v) for v in range(start, start+width)]
                for repeat in (False, True):
                    checked = labels(start, width, Pbits, rotate, repeat, stats)
                    for j, entry in enumerate(checked):
                        expected = {p:a for p, a in ref[j].items()
                                    if not repeat or p <= (1 << Pbits)}
                        assert entry == expected, (start+j, entry, expected)
                    stats["intervals"] += 1
                    stats["records"] += width
    assert min(stats[x] for x in ("extra_powers", "witness_hits", "duplicate_probes")) > 0
    print("PASS periodic products and full/short window descriptors")
    for name, value in sorted(stats.items()):
        print(name, value)


if __name__ == "__main__":
    run()

