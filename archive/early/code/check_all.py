"""Re-run the finite Python checks. Files stay untouched. Python 3.10+."""
import csv
import io
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
tasks = [
    ("labels.py",),
    ("verify.py",),
    ("wedge.py",),
    ("support.py",),
    ("prime_rows.py",),
    ("window.py",),
    ("outer.py",),
    ("reduce_to_window.py",),
    ("folded.py","--large"),
]


def main():
    for args in tasks:
        print("Checking",*args,flush=True)
        result = subprocess.run([sys.executable,"-B","-X","utf8",*args],
                                cwd=here,check=True,stdout=subprocess.PIPE,
                                encoding="utf-8")
        if args[0] in ("prime_rows.py","wedge.py"):
            rows = list(csv.DictReader(io.StringIO(result.stdout)))
            print(len(rows),"rows, last example", rows[-1])
        else:
            print(result.stdout.strip())
    print("All Python checks passed. C++ and Lean have separate commands in README.md.")


if __name__ == "__main__":
    main()
