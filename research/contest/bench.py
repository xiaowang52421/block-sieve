"""Measure exact solvers using the same generated inputs. Python 3.10 or newer."""
import argparse
import csv
import ctypes
import hashlib
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time


def measure(exe, inp, out):
    with inp.open("rb") as f, out.open("wb") as g:
        start = time.perf_counter_ns()
        with subprocess.Popen([str(exe)], stdin=f, stdout=g) as process:
            rc = process.wait()
            elapsed = time.perf_counter_ns() - start
            if rc:
                raise subprocess.CalledProcessError(rc, str(exe))
            peak = windows_peak(process) if os.name == "nt" else ""
    return f"{elapsed / 1e6:.3f}", peak


def windows_peak(process):
    class Counters(ctypes.Structure):
        _fields_ = [
            ("cb", ctypes.c_uint32),
            ("PageFaultCount", ctypes.c_uint32),
            ("PeakWorkingSetSize", ctypes.c_size_t),
            ("WorkingSetSize", ctypes.c_size_t),
            ("other", ctypes.c_size_t * 6),
        ]
    stats = Counters()
    stats.cb = ctypes.sizeof(stats)
    api = ctypes.WinDLL("psapi", use_last_error=True)
    ok = api.GetProcessMemoryInfo(
        ctypes.c_void_p(int(process._handle)), ctypes.byref(stats), stats.cb
    )
    if not ok:
        raise ctypes.WinError(ctypes.get_last_error())
    return stats.PeakWorkingSetSize // 1024


def elements(n):
    m = math.isqrt(n)
    return m + n // (m+1)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--gen", type=Path, required=True)
    p.add_argument("--program", action="append", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--sizes", nargs="+", default=["100000000", "1000000000", "10000000000",
                                                 "100000000000", "1000000000000", "many"])
    a = p.parse_args()
    if a.repeat < 1:
        p.error("repeat must be positive")
    executables = [prog.resolve(strict=True) for prog in a.program]
    with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as tmp, \
            a.out.open("w", newline="", encoding="utf-8") as report:
        writer = csv.writer(report)
        writer.writerow(["N", "outputs", "program", "run", "wall_ms", "peak_KiB", "sha256_unix"])
        inp, out = Path(tmp)/"case.in", Path(tmp)/"case.out"
        for job in a.sizes:
            count = (sum(elements(n) for n in range(1,10001))
                     if job == "many" else elements(int(job)))
            with inp.open("wb") as f:
                subprocess.run([str(a.gen.resolve()),job], stdout=f, check=True)
            ref = None
            for run in range(a.repeat):
                offset = run % len(executables)
                for prog in executables[offset:] + executables[:offset]:
                    elapsed, peak = measure(prog, inp, out)
                    data = out.read_bytes().replace(b"\r\n", b"\n")
                    digest = hashlib.sha256(data).hexdigest()
                    if data.count(b" ")+data.count(b"\n") != count:
                        raise AssertionError(f"wrong number of outputs for {job} {prog}")
                    if ref is None:
                        ref = data
                    elif data != ref:
                        raise AssertionError(f"disagreement for {job} {prog}")
                    writer.writerow([job,count,prog.stem,run+1,elapsed,peak,digest])
                    report.flush()
                    print(job,prog.stem,run+1,elapsed,peak,flush=True)


if __name__ == "__main__":
    main()
