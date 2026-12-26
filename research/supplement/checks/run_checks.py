"""Run the finite supplement tests. All computations are local and deterministic."""
from pathlib import Path
from subprocess import run
import sys

SCRIPTS = ("window_sieve.py", "rare_window.py", "packet_network.py",
           "window_geometry.py", "one_side.py", "address_gap.py",
           "extension_checks.py", "order_checks.py", "balance_checks.py")


def main():
    root = Path(__file__).resolve().parent
    if not __debug__:
        raise RuntimeError("Use Python without -O. The tests include assertions.")
    for name in SCRIPTS:
        print(f"--- {name} ---", flush=True)
        run([sys.executable, "-B", "-X", "utf8", str(root/name)],
            cwd=root, check=True)
    print("All supplement checks passed.")


if __name__ == "__main__":
    main()

