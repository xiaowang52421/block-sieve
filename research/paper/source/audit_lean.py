"""Type-check the local lemmas and inspect all their axioms using a local Lean installation."""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess


def theorem_names(source):
    stack = []
    names = []
    for line in source.splitlines():
        match = re.match(r"^(namespace|end|theorem) ([\w.]+)", line)
        if not match:
            continue
        kind, name = match.groups()
        if kind == "namespace":
            stack.append(name)
        elif kind == "end":
            if not stack or stack.pop() != name:
                raise ValueError(f"Mismatched namespace {name}")
        else:
            names.append(".".join([*stack, name]))
    if stack or not names:
        raise ValueError("Incomplete Lean source")
    return names


def main():
    parser = ArgumentParser()
    parser.add_argument("--lean", default="lean", help="Lean executable path")
    options = parser.parse_args()
    source = Path(__file__).with_name("LocalChecks.lean").read_text(encoding="utf-8")
    names = theorem_names(source)
    version = subprocess.check_output([options.lean, "--version"], encoding="utf-8")
    print(version.strip())
    program = source + "\n" + "\n".join(f"#print axioms {name}" for name in names) + "\n"
    output = subprocess.run([options.lean, "-DwarningAsError=true", "--stdin"],
                            input=program, capture_output=True, encoding="utf-8")
    if output.returncode:
        raise RuntimeError(output.stdout + output.stderr)
    reports = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                         output.stdout)
    if [name for name, _ in reports] != names:
        raise ValueError("Unexpected #print axioms output\n" + output.stdout)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    used = set()
    for name, deps in reports:
        current = {x.strip() for x in deps.split(",") if x.strip()}
        if current - allowed:
            raise ValueError(f"Unexpected axioms for {name}: {current - allowed}")
        used |= current
        print(name, ", ".join(sorted(current)) if current else "no axioms")
    print("theorems", len(reports))
    print("axioms", ", ".join(sorted(used)))
    print("PASS")


if __name__ == "__main__":
    main()
