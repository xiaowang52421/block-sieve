"""Check the sealed R6 executable through standard input / output only."""
import argparse
import csv
import hashlib
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
DIGEST={
    "r6":"13eaee6440fbe37ae11fb71a5d5f9696ca7d5d4f1bb193601fff2b1ee33ac4ea",
    "r6p1":"ac3b796a0e9a4a88f1d2cf0406753ab5b82ce70839a5a2b50faa1b974cbe5c7a",
    "r6p2":"8c5874ed2ea6efe65182466d4fd212b213045aadf60618da3570f389970f7abe",
}


def checked(output,expected,description):
    if output!=expected:
        at=next((i for i,(x,y) in enumerate(zip(output,expected)) if x!=y),
                min(len(output),len(expected)))
        raise RuntimeError(f"{description}: first differing output byte {at}")


def cases(full,folder):
    yield "many",10000
    for n in (1,2,3,4,8,9,10,9999,10000,10001,10002,15360**2,15360**2+15360):
        yield "signed",n
    for name in ("zero","minus","both_minus","digits","sparse"):
        yield name,1000000000000
    for n in (999999999989,999999999999,999999**2-1,999999**2,999999**2+1):
        yield "sparse",n
    if full:
        text=(folder/"check_default_grid.txt").read_text(encoding="utf-8-sig")
        points=set()
        for a,b in re.findall(r"n=\[([0-9]+),([0-9]+)\]",text):
            points.update((int(a)-1,int(a),int(b),int(b)+1))
        if len(points)<24:
            raise RuntimeError("length transition report is incomplete")
        for n in sorted(points):
            if 1<=n<1000000000000:
                yield "sparse",n
        for name in ("descend","constant","alternating","signed"):
            yield name,1000000000000


def main():
    parser=argparse.ArgumentParser()
    available=[v for v in DIGEST if (ROOT/"release"/v/"check_default_grid.txt").is_file()]
    parser.add_argument("--release",choices=available,default="r6p2")
    parser.add_argument("--full",action="store_true")
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    if args.out.exists():
        parser.error("choose an unused report path")
    folder=ROOT/"release"/args.release
    source=folder/"AstraHybrid.cpp"
    if hashlib.sha256(source.read_bytes()).hexdigest()!=DIGEST[args.release]:
        raise RuntimeError("unexpected release source")
    flags=["g++","-std=c++23","-O2","-DEVAL","-DONLINE_JUDGE","-Wall","-Wextra"]
    if os.name=="nt":
        flags+=["-static"]
    with TemporaryDirectory(dir=HERE) as tmp:
        path=Path(tmp)
        direct,main_exe,plain_exe=(path/f"{name}.exe" for name in ("oracle","native","avx2"))
        inp,expected=path/"trial.in",path/"trial.ans"
        for exe,origin,extra in ((direct,HERE/"extreme_cases.cpp",["-march=native"]),
                                 (main_exe,source,["-march=native"]),
                                 (plain_exe,source,["-mavx2","-mbmi2","-mlzcnt"])):
            subprocess.run([*flags,*extra,str(origin),"-o",str(exe)],check=True)
        with args.out.open("x",encoding="utf-8",newline="") as f:
            writer=csv.writer(f)
            writer.writerow(["mode","N","tests","values","input_zeros","input_P_minus_1",
                             "negative_differences","direct_terms","bytes_input","sha256_input",
                             "sha256_expected_LF","native_file","avx2_pipe"])
            for name,n in cases(args.full,folder):
                counts=subprocess.check_output([str(direct),name,str(n),str(inp),str(expected)],
                                               text=True).split()
                tests,values,*_=map(int,counts)
                data=inp.read_bytes()
                answer=expected.read_bytes()
                if answer.count(b"\n")!=tests or answer.count(b" ")+tests!=values:
                    raise RuntimeError("incorrect oracle shape")
                with inp.open("rb") as stream:
                    result=subprocess.check_output([str(main_exe)],stdin=stream)
                checked(result,answer,f"file/native {name} N={n}")
                result=subprocess.check_output([str(plain_exe)],input=data)
                checked(result,answer,f"pipe/AVX2 {name} N={n}")
                writer.writerow([name,n,*counts,len(data),hashlib.sha256(data).hexdigest(),
                                 hashlib.sha256(answer).hexdigest(),"OK","OK"])
                f.flush()
                print(name,n,values,flush=True)


if __name__=="__main__":
    main()
