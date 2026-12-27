"""Clean compilation and transitive axiom audit for BSV2 and all local imports.
With the pinned dependencies installed, run lake env python check.py --locked --jobs 1.
"""
from pathlib import Path
import argparse
import hashlib
from graphlib import TopologicalSorter
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
VENDOR = ROOT / 'vendor'
THIRD = {'BombieriVinogradov', 'PrimeNumberTheoremAnd', 'Robin1984'}
LOCAL = THIRD | {'BSV2'}
EXAMPLES = ('Examples.lean', 'KernelExamples.lean', 'PacketExamples.lean',
            'PrefixExamples.lean', 'SegmentExamples.lean', 'ShortExamples.lean',
            'UnitStepExamples.lean', 'SortedExamples.lean')
IMPORT = re.compile(r'(?m)^(?:(?:public|meta|private|all) )*import (?:all )?([\w.]+)')
STATEMENT = re.compile(r'(?m)^[ \t]*(?:@\[[^\n]*\][ \t]+)?(?:(?:private|protected)[ \t]+)?(?:lemma|theorem)[ \t]+')
FORBIDDEN = re.compile(r'\b(?:sorry|admit|native_decide|skipKernelTC)\b|(?m:^\s*(?:(?:private|public) )*axiom\s)')


def locked_paths():
    """Read the exact git dependencies in the Lake lock. Ignore ambient LEAN_PATH."""
    import json
    import tomllib

    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = lock["packages"]
    by_name = {p["name"]: p for p in packages}
    if len(by_name) != len(packages):
        raise RuntimeError("Duplicate name in lake-manifest.json")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    req, = config["require"]
    if req["name"] != "mathlib" or (by_name["mathlib"]["url"], by_name["mathlib"]["rev"]) != (req["git"], req["rev"]):
        raise RuntimeError("Mathlib pin differs from lakefile.toml")
    deps = ROOT / ".lake" / "packages"
    search = []
    for pkg in packages:
        name = pkg["name"]
        if pkg["type"] != "git" or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise RuntimeError(f"Unexpected dependency {name}")
        path = deps / name
        def git(*cmd):
            return subprocess.check_output(["git", "-C", str(path), *cmd], encoding="utf-8").strip()
        if git("rev-parse", "HEAD") != pkg["rev"] or git("status", "--porcelain", "--untracked-files=normal"):
            raise RuntimeError(f"{name} must be a clean checkout of {pkg['rev']}")
        objects = path / ".lake" / "build" / "lib" / "lean"
        if any((objects / n).exists() or (objects / (n + ".olean")).exists() for n in LOCAL):
            raise RuntimeError(f"Local object in dependency path {objects}")
        search.append(objects)
    upstream = json.loads((deps / "mathlib" / "lake-manifest.json").read_text(encoding="utf-8"))
    inherited = {p["name"]: p["rev"] for p in upstream["packages"]}
    locked = {n: p["rev"] for n, p in by_name.items() if n != "mathlib"}
    if inherited != locked:
        raise RuntimeError("Transitive dependency revisions differ from the Mathlib lock")
    return search

def inventory():
    files = {}
    for base, paths in ((ROOT, (ROOT / 'BSV2').rglob('*.lean')),
                        (VENDOR, VENDOR.rglob('*.lean'))):
        for f in sorted(paths, key=lambda p: p.relative_to(base).as_posix()):
            name = '.'.join(f.relative_to(base).with_suffix('').parts)
            if name in files or name.partition('.')[0] not in LOCAL:
                raise RuntimeError(f'Unexpected module path {f}')
            files[name] = (base, f.relative_to(base))
    deps = {}
    statements = 0
    dig = hashlib.sha256()
    for name, (base, path) in files.items():
        data = (base / path).read_bytes()
        dig.update(name.encode() + b'\0' + hashlib.sha256(data).digest())
        src = data.decode('utf-8')
        match = FORBIDDEN.search(src)
        if match:
            raise RuntimeError(f'Forbidden source token {match[0]!r} in {name}')
        deps[name] = {n for n in IMPORT.findall(src) if n.partition('.')[0] in LOCAL}
        if not deps[name] <= files.keys():
            raise RuntimeError(f'Missing imports of {name}: {deps[name]-files.keys()}')
        if base == ROOT:
            statements += len(STATEMENT.findall(src))
    mapping = (VENDOR / 'Licenses' / 'source-map.tsv').read_bytes()
    dig.update(b'source-map.tsv\0' + hashlib.sha256(mapping).digest())
    mapped = set()
    for row in mapping.decode('utf-8').splitlines()[1:]:
        p, upstream, current, flag = row.split('\t')
        name = '.'.join(Path(p).with_suffix('').parts)
        if files.get(name) != (VENDOR, Path(p)) or name in mapped:
            raise RuntimeError(f'Invalid source map entry {p}')
        source = (VENDOR / p).read_bytes().replace(b'\r\n', b'\n')
        if hashlib.sha256(source).hexdigest() != current or str(int(upstream != current)) != flag:
            raise RuntimeError(f'Hash or change flag mismatch for {p}')
        if flag == '1' and not source.startswith(b'-- Adapted for Lean'):
            raise RuntimeError(f'Missing change notice in {p}')
        mapped.add(name)
    if {n for n, (base, _) in files.items() if base == VENDOR} != mapped:
        raise RuntimeError('Incomplete third-party source map')
    # Reject even cycles that would be obscured by previously built imports.
    TopologicalSorter(deps).prepare()
    targets = files.keys() - set.union(*deps.values())
    expected = '\n'.join('import ' + name for name in sorted(targets))
    if (ROOT / 'BSV2.lean').read_text(encoding='utf-8').strip() != expected:
        raise RuntimeError('Unexpected module list in BSV2.lean. Expected\n' + expected)
    if not statements or {n.partition('.')[0] for n in files} != LOCAL:
        raise RuntimeError('Missing sources')
    for name in ('BSV2.lean', 'Audit.lean', 'lean-toolchain', 'lakefile.toml',
                 'lake-manifest.json', 'check.py', 'fetch_cache.py', 'Dependencies.lean', *EXAMPLES):
        raw = (ROOT / name).read_bytes()
        if name.endswith('.lean') and FORBIDDEN.search(raw.decode('utf-8')):
            raise RuntimeError(f'Forbidden source token in {name}')
        dig.update(name.encode() + b'\0' + hashlib.sha256(raw).digest())
    return files, deps, statements, dig.hexdigest()

def compile_all(args, out, files, deps):
    begin = time.monotonic()
    def phase(label):
        nonlocal begin
        end = time.monotonic()
        print(f'TIME {label} {end-begin:.1f} seconds', flush=True)
        begin = end

    if out.exists() and any(out.iterdir()):
        raise RuntimeError(f'Directory must be empty: {out}')
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    search = locked_paths() if args.locked else [
        Path(d).resolve() for d in env.get('LEAN_PATH', '').split(os.pathsep) if d]
    # Exclude every old local object directory, including Lake builds of this project.
    search = [d for d in search if not any((d/n).exists() or (d/(n+'.olean')).exists()
                                           for n in LOCAL)]
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out, *search]))
    if args.locked:
        env.pop('LEAN_SRC_PATH', None)
        print('LOCK verified git revisions and clean dependency trees', flush=True)
    def run(base, *argv):
        strict = ['-DwarningAsError=true']
        proc = subprocess.run([args.lean,'-j2',*strict,*map(str,argv)], env=env, cwd=base,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
        if proc.returncode or base == ROOT and proc.stdout:
            print(proc.stdout, end='', flush=True)
        proc.check_returncode()
        return proc.stdout
    def build(name):
        base, path = files[name]
        obj = (out / path).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = run(base, '-o', obj, path)
        if 'warning:' in log:
            raise RuntimeError(f'Compiler warning from {name}\n{log}')
        return log.count('warning:')
    # Prioritize the longest chains to keep both workers busy near the end.
    users = {n:set() for n in files}
    for n, parents in deps.items():
        for p in parents:
            users[p].add(n)
    depth = {}
    def priority(n):
        if n not in depth:
            depth[n] = 1 + max((priority(c) for c in users[n]), default=0)
        return depth[n]
    order = sorted(files, key=lambda n: (-priority(n), n))
    done, running, pending = set(), {}, set(files)
    warnings = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            for n in order:
                if len(running) >= args.jobs:
                    break
                if n in pending and deps[n] <= done:
                    pending.remove(n)
                    running[pool.submit(build,n)] = n
            if not running:
                raise RuntimeError(f'Import cycle: {pending}')
            completed,_ = wait(running, return_when=FIRST_COMPLETED)
            for f in completed:
                name = running.pop(f)
                warnings += f.result()
                done.add(name)
                print(f'OK {len(done)}/{len(files)} {name}', flush=True)
    print(f'SOURCE WARNINGS {warnings}', flush=True)
    run(ROOT, '-o', out/'BSV2.olean', 'BSV2.lean')
    phase('compile')
    result = run(ROOT,'Audit.lean')
    audited = set(re.findall(r'(?m)^AUDIT ([\w.]+) ', result))
    expected = done | {'BSV2'}
    if audited != expected or f'CHECKED {len(expected)} modules ' not in result or 'AXIOMS ' not in result:
        raise RuntimeError(f'Incomplete audit: {expected ^ audited}')
    phase('axioms')
    dependency_log = run(ROOT, 'Dependencies.lean')
    expected_roots = {
        'BSV2.RAM.Machine.UnitStep.classical': 'classical',
        'BSV2.Paper.classical_algorithm': 'classical',
        'BSV2.Paper.quarter': 'classical',
        'BSV2.Paper.quarter_rom': 'classical',
        'BSV2.RAM.Ascending.quarter': 'classical',
        'BSV2.RAM.Machine.UnitStep.uniform': 'adaptive',
        'BSV2.Paper.uniform_algorithm': 'adaptive',
        'BSV2.Paper.single': 'adaptive',
        'BSV2.Paper.main': 'adaptive',
        'BSV2.Paper.single_rom': 'adaptive',
        'BSV2.RAM.Ascending.single': 'adaptive',
        'BSV2.RAM.Ascending.main': 'adaptive',
    }
    rows = re.findall(r'(?m)^DEPENDENCY ([\w.]+) (\w+) anchors=([1-9]\d*) modules=([1-9]\d*) ', dependency_log)
    if len(rows) != len(expected_roots) or {n: k for n, k, _, _ in rows} != expected_roots:
        raise RuntimeError('Incomplete classical/adaptive dependency audit')
    if any((int(a), int(m)) != (23, 30) for _, _, a, m in rows):
        raise RuntimeError('Unexpected dependency assertion count')
    assertions = sum(int(a) + int(m) for _, _, a, m in rows)
    print(f'DEPENDENCIES {len(rows)} roots, {assertions} assertions', flush=True)
    phase('dependencies')
    if args.examples:
        for example in EXAMPLES:
            result = run(ROOT, '--run', example)
            if not result.startswith('PASS ') or 'warning:' in result:
                raise RuntimeError(f'Smoke test failed: {example}')
        phase('examples')
    if args.locked and locked_paths() != search:
        raise RuntimeError("The set of trusted package directories changed during the check")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--locked', action='store_true',
                    help='Check clean git dependencies and search only those object directories')
    ap.add_argument('--examples', action='store_true',
                    help='Run the separate executable smoke tests after the proof audit')
    ap.add_argument('--lean', default='lean')
    ap.add_argument('--objects', type=Path, help='New empty directory to keep checked objects')
    args = ap.parse_args()
    if not 1 <= args.jobs <= 16:
        ap.error('--jobs must be between 1 and 16')
    os.chdir(ROOT)
    start = time.monotonic()
    version = subprocess.check_output([args.lean,'--version'], encoding='utf-8').strip()
    print(version,flush=True)
    if 'version 4.36.0,' not in version:
        raise RuntimeError('Use Lean v4.36.0 as pinned in lean-toolchain')
    if args.locked and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' not in version:
        raise RuntimeError('Expected the pinned Lean 4.36.0 compiler commit')
    files, deps, count, digest = inventory()
    print(f'INPUT SHA256 {digest}', flush=True)
    with TemporaryDirectory(prefix='bslean-') as tmp:
        compile_all(args, args.objects.resolve() if args.objects else Path(tmp), files, deps)
    if inventory()[-1] != digest:
        raise RuntimeError('Build inputs changed during the check')
    project = sum(base == ROOT for base, _ in files.values())
    print(f'PASS {project} project modules, {count} named project theorem/lemma statements, '
          f'{len(files)-project} vendor modules, {time.monotonic()-start:.1f} seconds', flush=True)

if __name__ == '__main__':
    if sys.platform == 'win32':
        sys.stdout.reconfigure(encoding="utf-8")
    main()
