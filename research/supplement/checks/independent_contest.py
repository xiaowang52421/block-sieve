"""Build unmodified R6.2 and compare its public stdin/stdout with independent oracles.

Requires numpy, GNU C++23, an x86-64 processor with AVX2, BMI2 and LZCNT.
No online judge, no code from the contest verification harness.
"""
from bisect import bisect_right
from hashlib import sha256
from math import isqrt
from itertools import accumulate
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess

import numpy as np

MOD = 998244353
EXPECTED = "8c5874ed2ea6efe65182466d4fd212b213045aadf60618da3570f389970f7abe"


def points(n):
    m = isqrt(n)
    return list(range(1, m+1)) + [n//v for v in range(n//(m+1), 0, -1)]


def sparse_mass(pts, rng, k):
    keys = rng.sample(pts, min(len(pts), k))
    values = [rng.choice([1, MOD-1, rng.randrange(1, MOD)]) for _ in keys]
    data = dict(zip(keys, values, strict=True))
    return data, [v % MOD for v in accumulate(data.get(x, 0) for x in pts)]


def write_case(file, n, A, B):
    file.write(str(n)+"\n")
    for line in (A, B):
        file.write(" ".join(map(str, line))+"\n")


def check(exe, filename, expected, tag):
    with filename.open("rb") as src:
        raw = subprocess.run([str(exe)], stdin=src, stdout=subprocess.PIPE,
                             check=True, timeout=90).stdout
    got = np.fromstring(raw.decode("ascii"), sep=" ", dtype=np.int64)
    assert len(got) == len(expected)
    assert np.array_equal(got, expected), (tag, np.flatnonzero(got != expected)[:10])
    print(tag, len(got), sha256(got.astype("<u4").tobytes()).hexdigest(), flush=True)


def run_multi(exe, filename):
    rng = Random(241656)
    answer = []
    with filename.open("w", encoding="ascii", newline="\n") as file:
        file.write("10000\n")
        for n in range(1, 10001):
            d = points(n)
            x, F = sparse_mass(d, rng, rng.randint(2, 10))
            y, G = sparse_mass(d, rng, rng.randint(2, 12))
            pairs = sorted((i*j, a*b % MOD) for i, a in x.items() for j, b in y.items())
            positions = [u for u, _ in pairs]
            prefix = [0]+list(accumulate(t for _, t in pairs))
            answer.extend(prefix[bisect_right(positions, k)] % MOD for k in d)
            write_case(file, n, F, G)
    check(exe, filename, np.array(answer, dtype=np.int64), "point-pair multisample")


def run_dense(exe, filename, n):
    rng = np.random.default_rng(17+n)
    x = rng.integers(0, MOD, n+1, dtype=np.int64)
    y = rng.integers(0, MOD, n+1, dtype=np.int64)
    x[0] = y[0] = 0
    coeff = np.zeros(n+1, dtype=np.int64)
    for i in range(1, n+1):
        coeff[i::i] += x[i]*y[1:n//i+1] % MOD
    d = points(n)
    with filename.open("w", encoding="ascii", newline="\n") as file:
        file.write("1\n")
        write_case(file, n, x.cumsum()[d] % MOD, y.cumsum()[d] % MOD)
    check(exe, filename, coeff.cumsum()[d] % MOD, "literal convolution "+str(n))


def run_large(exe, filename, n, transpose):
    # One input is a sparse point measure, the other an arbitrary prefix table.
    m = isqrt(n)
    d = np.concatenate((np.arange(1, m+1), n//np.arange(n//(m+1), 0, -1)))
    A = np.zeros_like(d)
    B = np.random.default_rng(23).integers(0, MOD, len(d), dtype=np.int64)
    B[::5] = 0
    B[3::13] = MOD-1
    raw_values = [1, 2, 3, 41, 8191, 8400, 8401, 9582, 10001, 20131, m-1, m,
                  n//m, n//(m-1), n//65521, n//13, n]
    ids = np.unique(np.searchsorted(d, raw_values))
    F = np.zeros_like(d)
    ext = np.append(B, 0)
    for i, p in enumerate(ids):
        a = (i*817381+MOD-1) % MOD
        A[p] = a
        q = d//d[p]
        loc = np.searchsorted(d, q)
        assert np.all(d[loc][q != 0] == q[q != 0])
        loc[q == 0] = len(B)
        F[:] = (F+a*ext[loc]) % MOD
    A = A.cumsum() % MOD
    with filename.open("w", encoding="ascii", newline="\n") as file:
        file.write("1\n")
        write_case(file, n, *( (B, A) if transpose else (A, B) ))
    check(exe, filename, F, "sparse vs dense "+str(n)+(" T" if transpose else ""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source", type=Path)
    src = ap.parse_args().source.resolve(strict=True)
    assert sha256(src.read_bytes()).hexdigest() == EXPECTED
    with TemporaryDirectory() as d:
        exe = Path(d)/"trial.exe"
        filename = Path(d)/"case.txt"
        flags = ["g++", "-std=c++23", "-O2", "-DEVAL", "-DONLINE_JUDGE", "-march=native"]
        if os.name == "nt":
            flags.append("-static")
        subprocess.run([*flags, str(src), "-o", str(exe)], check=True, timeout=180)
        run_multi(exe, filename)
        for n in (1777, 99856, 100017):
            run_dense(exe, filename, n)
        run_large(exe, filename, 10**12, False)
        run_large(exe, filename, 999999999989, True)


if __name__ == "__main__":
    main()

