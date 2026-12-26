"""Warm in-process benchmark. Accept only a local checked copy of V7."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from normalize_v7 import prepare


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("reference",type=Path)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--rounds",type=int,default=18)
    args=parser.parse_args()
    if args.out.exists():
        parser.error("output already exists")
    src=prepare(args.reference)
    stop=src.index("\nnamespace io {",src.index("void solve("))
    with (ROOT/"release/r6p2/wall.csv").open(encoding="utf8") as f:
        digests={r["N"]:r["sha256_unix"] for r in csv.DictReader(f)}
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        path=Path(temp)
        (path/"checked.inc").write_text(src[:stop]+"\n",encoding="utf8")
        flags=["g++","-std=c++23","-O2","-DEVAL","-DONLINE_JUDGE","-march=native",
               "-I",str(path),"-I",str(ROOT)]
        if os.name=="nt":
            flags.append("-static")
        exe=path/"core.exe"
        subprocess.run([*flags,str(ROOT/"audit/kernel.cpp"),"-o",str(exe)],check=True)
        rows=subprocess.check_output([str(exe),str(args.rounds),str(path)],text=True).splitlines()
        verified={}
        with args.out.open("x",encoding="utf8",newline="") as f:
            w=csv.writer(f)
            w.writerow(["N","outputs","program","run","wall_ms","peak_KiB","sha256_unix"])
            for line in rows:
                n,d,name,run,ns=line.split()
                if n not in verified:
                    digest=hashlib.sha256((path/f"{n}.txt").read_bytes()).hexdigest()
                    if digest!=digests[n]:
                        raise RuntimeError(f"different data from wall table at {n}")
                    verified[n]=digest
                w.writerow([n,d,name,run,f"{int(ns)/1e6:.3f}","",verified[n]])
            if len(verified)!=7 or len(rows)!=7*args.rounds*3:
                raise RuntimeError("incomplete benchmark")
        print("verified rows",len(rows))


if __name__=="__main__":
    main()
