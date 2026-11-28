"""Report canonical cubes contained in a checked pin family, including reflections.

Input on stdin is the JSONL emitted by Connor Anderson's pinned generate.py.
"""
import argparse
import json
from pathlib import Path
import sys


def read_pins(path):
    lines = path.read_text().splitlines()
    if len(lines) != 2:
        raise ValueError('a pin file has two lines')
    return tuple(set(map(int, line.split())) for line in lines)


def reflect(points):
    return {213 - x for x in points}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pins', nargs='+', type=Path)
    args = parser.parse_args()
    families = [read_pins(path) for path in args.pins]
    for pos, neg in families.copy():
        families.append((reflect(pos), reflect(neg)))
    covered = []
    ids = set()
    for line in sys.stdin:
        row = json.loads(line)
        if row['N'] != 212 or row['K'] != 44 or row['chunk_id'] in ids:
            raise ValueError('unexpected or duplicate cube')
        ids.add(row['chunk_id'])
        positive, negative = set(row['fixed_in']), set(row['fixed_out'])
        if any(p <= positive and n <= negative for p, n in families):
            covered.append(row['chunk_id'])
    if ids != set(range(7316)):
        raise ValueError('incomplete reference enumeration')
    print(*sorted(covered))
