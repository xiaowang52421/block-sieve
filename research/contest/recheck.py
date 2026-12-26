"""Validate a sealed single-file release locally. No network or judge access."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent


def verify_hashes(folder):
    for row in (folder / "SHA256SUMS.txt").read_text(encoding="utf-8-sig").splitlines():
        digest, filename = row.split("  ", 1)
        if sha256((folder / filename).read_bytes()).hexdigest() != digest.lower():
            raise RuntimeError(f"altered file {folder / filename}")


def main():
    parser = ArgumentParser()
    supported=[s for s in ("r5","r6","r6p1","r6p2") if (root/"release"/s/"SHA256SUMS.txt").is_file()]
    parser.add_argument("version", choices=supported)
    parser.add_argument("--large", action="store_true")
    parser.add_argument("--avx2", action="store_true")
    parser.add_argument("--grid", action="store_true", help="certify default thresholds")
    args = parser.parse_args()
    folder = root / "release" / args.version
    verify_hashes(folder)
    print("checksums OK", flush=True)
    flags = ["g++", "-std=c++23", "-O2", "-DEVAL", "-DONLINE_JUDGE", "-I", str(root)]
    flags += ["-mavx2", "-mbmi2", "-mlzcnt"] if args.avx2 else ["-march=native"]
    if args.version=="r5":
        flags += ["-DASTRA_GRID_R5"]
    if os.name == "nt":
        flags += ["-static"]
    with TemporaryDirectory(dir=root) as tmp:
        exe = Path(tmp) / "run.exe"
        for harness in ["check_adaptive"] + (["check_default_grid"] if args.grid else []):
            text = (root / (harness + ".cpp")).read_text(encoding="utf-8")
            source = Path(tmp) / "validate.cpp"
            include = f'#include "release/{args.version}/AstraHybrid.cpp"'
            source.write_text(text.replace('#include "hybrid.cpp"', include), encoding="utf-8")
            subprocess.run([*flags, str(source), "-o", str(exe)], check=True)
            mode = ["--large"] if args.large and harness == "check_adaptive" else []
            subprocess.run([str(exe), *mode], check=True)


if __name__ == "__main__":
    main()
