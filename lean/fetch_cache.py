"""Fetch the exact Mathlib import closure for the stand-alone checker."""
import os
from pathlib import Path
import subprocess
import tempfile

import check


def main():
    os.chdir(check.ROOT)
    env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE='1')
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    subprocess.run(['lake', 'env', 'lean', '--version'], env=env, check=True)
    check.locked_paths()
    files, _, _, before = check.inventory()
    imports = sorted({n for base, path in files.values()
                      for n in check.IMPORT.findall((base / path).read_text(encoding='utf-8'))
                      if n.partition('.')[0] in {'Mathlib', 'Batteries'}})
    if not imports:
        raise RuntimeError('No Mathlib dependencies found')
    print(f'CACHE {len(imports)} direct imports', flush=True)
    # A normal import exposes the interpreter entries of all Cache modules.
    # No C compiler or C headers are required.
    subprocess.run(['lake', 'build', 'Cache.Main:olean'], env=env, check=True)
    with tempfile.TemporaryDirectory(prefix='bsv2-cache-') as tmp:
        driver = Path(tmp) / 'CacheDriver.lean'
        driver.write_bytes(b'import Cache.Main\n')
        subprocess.run(['lake', 'env', 'lean', '--run', str(driver), 'get', *imports],
                       env=env, check=True)
    check.locked_paths()
    if check.inventory()[-1] != before:
        raise RuntimeError('Project sources changed while preparing the cache')


if __name__ == '__main__':
    main()
