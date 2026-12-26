"""Run independent checks. Python 3.10+ and NumPy. Output stays in the chosen folder."""
from pathlib import Path
from subprocess import run
import sys

def checks(folder):
    folder.mkdir(exist_ok=True,parents=True)
    base=Path(__file__).resolve().parent
    for source,out in [
            ("verify_lifts","lifts.txt"),
            ("dyadic_flag","dyadic.csv"),
            ("koszul7","koszul7.csv"),
            ("prefix_energy","energy.txt"),
            ("linear_approx","approximations.csv"),
            ("check_blocks","blocks.txt")]:
        data=run([sys.executable,"-B","-X","utf8",str(base/(source+".py"))],
                 stdout=-1,check=True).stdout.decode("utf-8").replace("\r\n","\n")
        target=folder/out
        target.write_text(data,encoding="utf-8")
        print(source,"passed",len(data.splitlines()),"lines",flush=True)

if __name__=="__main__":
    checks(Path(sys.argv[1]) if len(sys.argv)>1 else Path("recomputed"))

