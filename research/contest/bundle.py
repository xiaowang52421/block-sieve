"""Build one self-contained GNU C++23 submission from the maintained headers."""
import argparse
from pathlib import Path
import re


def bundle(src, seen):
    if src in seen:
        return []
    seen.add(src)
    lines=[]
    for line in src.read_text(encoding="utf-8").splitlines():
        inc=re.fullmatch(r'#include "([a-z_]+\.hpp)"',line)
        if inc:
            header=src.parent/inc[1]
            if header not in seen:
                lines+=["",f"// ---- {inc[1]} ----"]
                lines+=bundle(header,seen)
        elif line!="#pragma once":
            lines.append(line)
    return lines


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("destination",type=Path)
    args=p.parse_args()
    root=Path(__file__).resolve().parent
    text="\n".join(bundle(root/"hybrid.cpp",set()))+"\n"
    args.destination.parent.mkdir(parents=True,exist_ok=True)
    args.destination.write_text(text,encoding="utf-8",newline="\n")
