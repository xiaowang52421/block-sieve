"""A bounded-width binary label constructor for W2 of the word-RAM note.

Uses integer operations only; the largest working integers have O(log n)
bits. The verifier at the bottom also uses exact high powers as an oracle.
"""
from random import Random


class FixedLog:
    def __init__(self, n):
        if n < 1:
            raise ValueError("n must be positive")
        w = n.bit_length()
        self.r = (w+9)//10
        self.unit = 1 << (8*w+64)
        grid = 1 << self.r
        steps = 4*w+64

        def ln_grid(h):
            # ln(h/grid), computed in fixed point via 2 atanh(z).
            z = (h-grid)*self.unit//(h+grid)
            z2 = z*z//self.unit
            term, accum = z, 0
            for j in range(steps):
                accum += term//(2*j+1)
                term = (term*z2)//self.unit
            return 2*accum

        self.ln2 = ln_grid(2*grid)
        self.table = [ln_grid(h) for h in range(grid, 2*grid)]

    def binary(self, a):
        # Return a fixed-point integer approximation to log_2(a), 1 <= a <= n.
        e = a.bit_length()-1
        h = (a << self.r) >> e
        U = self.unit
        delta = (((a << self.r)-(h << e))*U)//(h << e)
        term, s = delta, self.table[h-(1 << self.r)]
        for j in range(1, 31):
            u = term//j
            s += u if j % 2 else -u
            term = (term*delta)//U
        return e*U + (s*U)//self.ln2

    def upper(self, x, y, scale):
        U = self.unit
        val = scale*(self.binary(x)-self.binary(y))
        return (val+U//2+U-1)//U


def check_label(logs, x, y, s):
    a, b = x**s, y**s
    k = logs.upper(x, y, s)
    # Compare 2^(k-2) <= (x/y)^s <= 2^k by shifts only.
    assert (b << max(0, k-2)) <= (a << max(0, 2-k)), (x, y, s, k)
    assert (a << max(0, -k)) <= (b << max(0, k)), (x, y, s, k)


def run():
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks are active.")
    rng = Random(241224)
    cnt = 0
    for n in (1, 2, 31, 255, 512, 4096, 65536, 10**10, 10**14, 2**63-1):
        logs = FixedLog(n)
        sample = {1, n} | {rng.randrange(1, n+1) for _ in range(75)}
        for j in range(n.bit_length()):
            sample.update(x for x in (2**j-1, 2**j, 2**j+1) if 1 <= x <= n)
        for x in sorted(sample):
            for y in (1, n, rng.randrange(1, n+1)):
                for s in (1, 7, 32, 127, 1024):
                    check_label(logs, x, y, s)
                    cnt += 1
    print(f"PASS: {cnt} one-sided label comparisons by exact powers")


if __name__ == "__main__":
    run()

