"""Check the sealed report locally with only the Python standard library."""
from collections import defaultdict
from contextlib import redirect_stdout
import csv
import io
import math
from pathlib import Path
import re
from statistics import median
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from recheck import verify_hashes
from summarize import summarize

RELEASE=ROOT/"release/r6p2"


def size(n):
    m=math.isqrt(n)
    return m+n//(m+1)


def check_times(source,summary,names,rounds,jobs,digests):
    windows=defaultdict(list)
    values=defaultdict(lambda:defaultdict(list))
    path=RELEASE/source
    with path.open(encoding="utf-8-sig") as f:
        rows=list(csv.DictReader(f))
    for row in rows:
        n=row["N"]
        count=int(row["outputs"])
        expected=sum(size(v) for v in range(1,10001)) if n=="many" else size(int(n))
        if count!=expected:
            raise RuntimeError(f"incorrect output count at {n}")
        digest=row["sha256_unix"]
        if not re.fullmatch("[0-9a-f]{64}",digest) or digests.setdefault(n,digest)!=digest:
            raise RuntimeError(f"hash mismatch at {n}")
        run=int(row["run"])
        label=row["program"]
        windows[(n,run)].append(label)
        values[n][label].append(float(row["wall_ms"]))
    if len(values)!=jobs or len(rows)!=jobs*rounds*len(names):
        raise RuntimeError(f"incomplete job set in {source}")
    for n in values:
        for k in range(rounds):
            start=k%len(names)
            if windows[(n,k+1)]!=names[start:]+names[:start]:
                raise RuntimeError(f"incorrect rotation at {n} round {k+1}")
    output=io.StringIO()
    with redirect_stdout(output):
        summarize(path)
    if (RELEASE/summary).read_text(encoding="utf-8-sig").strip()!=output.getvalue().strip():
        raise RuntimeError(f"summary mismatch at {summary}")
    print(source,"records",len(rows),"balanced",rounds//len(names),"per position")
    return values


def main():
    verify_hashes(RELEASE)
    print("release digests OK")
    digests={}
    main_values=check_times("wall.csv","quartiles.md",
                            ["normalized","r2","r4","r5","r6","r6p2"],18,9,digests)
    check_times("avx2-only.csv","avx2-only.md",["v7avx2","r6p2avx2"],10,4,digests)
    check_times("kernel.csv","kernel.md",["v7","r6p2","outer_only"],18,7,digests)
    for n,programs in main_values.items():
        a,b=programs["normalized"],programs["r6p2"]
        print(n,"median reduction",f"{100*(1-median(b)/median(a)):.2f}%",
              "paired wins",sum(x>y for x,y in zip(a,b)))
    with (RELEASE/"extremes.csv").open(encoding="utf-8-sig") as f:
        rows=list(csv.DictReader(f))
    if len(rows)!=52 or sum(r["N"]=="1000000000000" for r in rows)!=9:
        raise RuntimeError("missing external files")
    for r in rows:
        if r["native_file"]!="OK" or r["avx2_pipe"]!="OK":
            raise RuntimeError("external test failed")
    for k in ["tests","values","input_zeros","input_P_minus_1","negative_differences","direct_terms"]:
        print(k,sum(int(r[k]) for r in rows))


if __name__=="__main__":
    main()
