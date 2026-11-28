"""Generate and immediately verify a trace without storing its bytes on disk."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

def certify(solver, checker, pins, target):
    with tempfile.TemporaryDirectory() as temp:
        fifo = Path(temp) / 'trace'
        os.mkfifo(fifo)
        reader = subprocess.Popen([checker, pins, fifo, str(target)], stdout=subprocess.PIPE, text=True)
        try:
            result = subprocess.run([solver, pins, fifo, str(target)], capture_output=True, text=True, check=True)
            output, _ = reader.communicate()
            if not result.stdout.startswith('UNSAT nodes ') or reader.returncode != 0:
                raise RuntimeError((result.stdout, output))
            n = int(result.stdout.split()[2])
            if output.strip() != f'verified upper bound {target-1}; checked {n} nodes':
                raise ValueError('result mismatch')
            return dict(target=target, nodes=n, bound=target-1, input=Path(pins).read_text().splitlines())
        finally:
            if reader.poll() is None:
                reader.kill()
                reader.wait()

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pins')
    parser.add_argument('--target', type=int, default=44)
    parser.add_argument('--solver', default='./solve_target')
    parser.add_argument('--checker', default='./verify_target')
    args=parser.parse_args()
    print(json.dumps(certify(args.solver, args.checker, args.pins, args.target)))
