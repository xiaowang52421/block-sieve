"""Summarize the distribution of wall times while checking all sample hashes."""
import argparse
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles


def summarize(path):
    data=defaultdict(lambda:defaultdict(list))
    checks={}
    for row in csv.DictReader(path.open(encoding="utf-8-sig")):
        n=row["N"]
        pair=row["outputs"],row["sha256_unix"]
        if checks.setdefault(n,pair)!=pair:
            raise ValueError(f"non-identical output hashes for {n}")
        data[n][row["program"]].append(row)
    print("| n | 程序 | 次数 | 中位数 ms | 25%–75% ms | 极差 ms | 峰值 MiB | 输出数 |")
    print("|---:|:---|---:|---:|---:|---:|---:|---:|")
    for n,cases in data.items():
        for name,rows in cases.items():
            values=[float(r['wall_ms']) for r in rows]
            q1,q2,q3=quantiles(values,n=4,method="inclusive")
            if q2!=median(values):
                raise ArithmeticError("median mismatch")
            mem=max((int(r['peak_KiB']) for r in rows if r['peak_KiB']),default=None)
            ram=f"{mem/1024:.2f}" if mem is not None else "未测"
            print(f"| {n} | {name} | {len(values)} | {q2:.3f} | {q1:.3f}–{q3:.3f} | "
                  f"{min(values):.3f}–{max(values):.3f} | {ram} | {checks[n][0]} |")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("csv",type=Path)
    summarize(parser.parse_args().csv)
