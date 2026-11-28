"""Check manifest coverage, regenerate certificates and replay them with Lean Std."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from encoding import encode, node, values


def digest(path):
    with path.open('rb') as file:
        return hashlib.file_digest(file, 'sha256').hexdigest()


def checked_cover(leaves):
    paths = [row['path'] for row in leaves]
    if len(paths) != len(set(paths)) or any(set(p) - {'0', '1'} for p in paths):
        raise ValueError('duplicate or nonbinary path')
    paths = set(paths)
    for path in paths:
        if any(path[:i] in paths for i in range(len(path))):
            raise ValueError('overlapping leaves')
    depth = max(map(len, paths))
    if sum(1 << (depth - len(p)) for p in paths) != 1 << depth:
        raise ValueError('incomplete binary decision tree')


def replay(row, directory, cadical, lean):
    path = row['path']
    required, excluded = node(path)
    if list(values(required)) != row['fixed_in'] or list(values(excluded)) != row['fixed_out']:
        raise ValueError('pin mismatch for ' + path)
    cnf = directory / (path + '.cnf')
    proof = directory / (path + '.lrat')
    encode(path, cnf)
    if digest(cnf) != row['cnf_sha256']:
        raise ValueError('DIMACS digest mismatch for ' + path)
    result = subprocess.run([cadical, '-q', '--lrat', cnf, proof], capture_output=True, text=True)
    if result.returncode != 20 or 's UNSATISFIABLE' not in result.stdout:
        raise RuntimeError('CaDiCaL failed on ' + path)
    result = subprocess.run([lean, '--run', str(Path(__file__).with_name('Replay.lean')), cnf, proof],
                            check=True, capture_output=True, text=True)
    if 'verified UNSAT' not in result.stdout:
        raise ValueError('missing Lean acceptance for ' + path)
    original = digest(proof) == row['lrat_sha256']
    print(path, result.stdout.strip(), 'original proof' if original else 'new valid proof', flush=True)
    cnf.unlink()
    proof.unlink()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--path', help='replay only this manifest leaf')
    parser.add_argument('--cadical', default=shutil.which('cadical') or 'cadical')
    parser.add_argument('--lean', default=shutil.which('lean') or 'lean')
    args = parser.parse_args()
    leaves = json.loads(Path(__file__).with_name('manifest.json').read_text())
    checked_cover(leaves)
    selected = [row for row in leaves if args.path is None or row['path'] == args.path]
    if not selected:
        parser.error('unknown manifest path')
    with tempfile.TemporaryDirectory() as tmp:
        for row in selected:
            replay(row, Path(tmp), args.cadical, args.lean)
    print('verified leaves:', len(selected), 'of', len(leaves))
