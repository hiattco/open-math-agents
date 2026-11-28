"""Generate the exact cube-7206 CNF for a deterministic binary decision path."""
import argparse
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path

SIZE = 212
TARGET = 44
FIXED = (1, 3, 7, 9, 103, 105, 108, 110, 204, 206, 210, 212)
BOUNDARY = set(range(1, 10)) | set(range(103, 111)) | set(range(204, 213))


def mask(points):
    return sum(1 << (v - 1) for v in points)


def values(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()
        bits -= bit


def completions(a, b):
    points = [2 * a - b, 2 * b - a]
    if (a + b) % 2 == 0:
        points.append((a + b) // 2)
    return mask(v for v in points if 1 <= v <= SIZE)


COMPLETE = {(a, b): completions(a, b) for a, b in combinations(range(1, SIZE + 1), 2)}


def available_graph(required, excluded):
    remaining = ((1 << SIZE) - 1) & ~(required | excluded)
    for a, b in combinations(values(required), 2):
        remaining &= ~COMPLETE[a, b]
    graph = {}
    for vertex in values(remaining):
        neighbors = (COMPLETE[min(vertex, p), max(vertex, p)] for p in values(required))
        graph[vertex] = reduce(or_, neighbors, 0) & remaining
    return remaining, graph


def node(path):
    required, excluded = mask(FIXED), mask(BOUNDARY - set(FIXED))
    for decision in path:
        if decision not in '01':
            raise ValueError('nonbinary path')
        _, graph = available_graph(required, excluded)
        vertex = max(graph, key=lambda v: graph[v].bit_count())
        if decision == '1':
            required |= mask([vertex])
        else:
            excluded |= mask([vertex])
    return required, excluded


def clique_partition(remaining, graph):
    while remaining:
        clique = []
        candidates = remaining
        while candidates:
            vertex = max(values(candidates), key=lambda v: (graph[v] & candidates).bit_count())
            clique.append(vertex)
            remaining &= ~mask([vertex])
            candidates &= graph[vertex]
        yield clique


def encode(path, output):
    required, excluded = node(path)
    remaining, graph = available_graph(required, excluded)
    vertices = list(values(remaining))
    clauses = []
    variable_count = SIZE

    def fresh_variable():
        nonlocal variable_count
        variable_count += 1
        return variable_count

    for a in vertices:
        for b in values(graph[a]):
            if a < b:
                clauses.append([-a, -b])
    for a, c in combinations(vertices, 2):
        midpoint = (a + c) // 2
        if (a + c) % 2 == 0 and remaining & mask([midpoint]):
            clauses.append([-a, -midpoint, -c])

    needed = TARGET - required.bit_count()
    level = []
    for clique in clique_partition(remaining, graph):
        if len(clique) == 1:
            level.append(clique)
        else:
            indicator = fresh_variable()
            clauses.append([-indicator, *clique])
            clauses.extend([-v, indicator] for v in clique)
            level.append([indicator])

    def merge(left, right):
        # Output k-1 means at least k groups have a selected vertex.
        parent = [fresh_variable() for _ in range(min(needed, len(left) + len(right)))]
        for i in range(len(left) + 1):
            for j in range(len(right) + 1):
                k = i + j
                if 0 < k <= len(parent):
                    terms = ([-left[i - 1]] if i else []) + ([-right[j - 1]] if j else [])
                    clauses.append([*terms, parent[k - 1]])
                if k < len(parent):
                    terms = ([left[i]] if i < len(left) else []) + ([right[j]] if j < len(right) else [])
                    clauses.append([*terms, -parent[k]])
        return parent

    if needed > 0:
        while len(level) > 1:
            level = [merge(level[i], level[i + 1]) if i + 1 < len(level) else level[i]
                     for i in range(0, len(level), 2)]
        clauses.append([level[0][needed - 1]] if level and len(level[0]) >= needed else [])

    with output.open('w', encoding='ascii', newline='\n') as stream:
        print('p cnf', variable_count, len(clauses), file=stream)
        for clause in clauses:
            print(*clause, 0, file=stream)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', help='binary decisions, 1 includes the selected vertex')
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    encode(args.path, args.output)
