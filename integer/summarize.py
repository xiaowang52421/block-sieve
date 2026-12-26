"""Summarize a complete four-way benchmark. Python 3.9+."""
import csv
import sys
from collections import defaultdict
from statistics import median
from decimal import Decimal

def check(flag):
    if not flag:
        raise ValueError("Incomplete result, inconsistent order or checksum mismatch")

names = ("wiki_acl", "blockconv", "original", "fast")
groups = defaultdict(lambda: defaultdict(list))
with open(sys.argv[1] if len(sys.argv)>1 else "wiki.csv", encoding="utf-8-sig") as f:
    for row in csv.DictReader(f):
        groups[int(row["n"])][int(row["round"])].append(row)
check(groups)
print("n,wiki_ms,block_ms,original_ms,fast_ms,wiki_over_fast,acl_ms,other_wiki_ms")
for n, reps in sorted(groups.items()):
    by_name = defaultdict(list)
    ntt, other = [], []
    check(sorted(reps)==list(range(1,len(reps)+1)))
    for k, rows in reps.items():
        check(len(rows)==4 and len(set(row["hash64"] for row in rows))==1)
        for pos, row in enumerate(rows):
            name = row["method"]
            check(name==names[(pos+k-1)%4] and int(row["position"])==pos+1)
            val = Decimal(row["seconds"])*1000
            by_name[name].append(val)
            if name=="wiki_acl":
                ntt.append(Decimal(row["acl_seconds"])*1000)
                other.append(val-ntt[-1])
    times = [median(by_name[x]) for x in names]
    print(n, *times, round(times[0]/times[3],2), median(ntt),median(other),sep=",")
