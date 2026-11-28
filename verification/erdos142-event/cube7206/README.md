# Cube 7206 has maximum 38 in the 212-point problem

Every subset of {1,…,212} with the membership requirements below and no nontrivial three-term arithmetic progression has at most 38 elements, and the included witness attains 38. The requirements are cube 7206 (zero-based) in [Connor Anderson's enumeration](https://github.com/connoranderson/open-math-agents/tree/ecf21f63170a3651a147d808fb65230a2b28e128/research/erdos-142/r3-212-cover). The masks are (325, 325, 165). The exact maximum applies to this cube. The full problem has 7,316 canonical cubes.

* Required: 1, 3, 7, 9, 103, 105, 108, 110, 204, 206, 210, 212.
* Excluded: 2, 4, 5, 6, 8, 104, 106, 107, 109, 205, 207, 208, 209, 211.

## Reproduce the original exclusion of 44 points

With a C++20 compiler on Linux, in this directory:

```sh
g++ -std=c++20 -O3 -march=native solve.cpp -o solve
g++ -std=c++20 -O3 -march=native verify.cpp -o verify
./solve root.pins root.tree
sha256sum root.tree
./verify root.pins root.tree
```

The generator emits 661,910,216 bytes in a deterministic order. SHA-256 is `59eb8bedc4d7daa5088540a51198a50ae0ed5b07c677cd391dd56cd594421580`. The independent verifier reports `verified upper bound 43; checked 6120400 nodes`. The trace can also be streamed through a named pipe. The source code and input are sufficient to regenerate it.

## Why the verifier yields an upper bound

At a node, P contains the points already included. Each pair of candidate points that completes a progression with a member of P is incompatible. Such a pair cannot be taken together. The generator submits an ordered partition of the available candidates into cliques of pairwise incompatible points. The verifier computes incompatibility directly from the three possible midpoint equations. It verifies every pair within each clique and checks that every available candidate occurs exactly once.

A set selecting only the first c cliques can add at most c points. If 44−|P| points are needed, the verifier therefore checks one child for each possible last selected vertex whose clique index is at least 44−|P|. In that child it includes the vertex, excludes all later vertices, and removes incompatible vertices. A leaf can also close if there are too few available vertices. The root input and complete consumption of its trace are checked. The verifier uses its own representation and never calls the search heuristic.

The companion file `CliqueCertificates.lean` proves the conflict-pair, cardinality-leaf, clique-leaf and include/exclude rules for the project's `Set.IsAPOfLengthFree 3`. It imports `ShortIntervals.lean` in the parent directory. These generic rules are kernel-checked. The C++ verifier performs the concrete trace replay.

## Positive pins and lower witness

All fourteen negative pins follow from the twelve positives: every excluded position completes a progression with two required points. `ForcedPins.lean` proves this implication for the project predicate. `Witness.lean` gives an explicit 38-point set obeying all pins and proves its size, range, and progression-freeness in the Lean kernel.

## Target-parameterized replay

The following builds the target-parameterized generator and independent verifier. The trace goes through a FIFO, so disk usage stays small.

```sh
g++ -std=c++20 -O3 -march=native solve_target.cpp -o solve_target
g++ -std=c++20 -O3 -march=native verify_target.cpp -o verify_target
python3 stream.py root.pins --target 44
```

## SAT encoding

`encoding.py` chooses a free vertex of maximum conflict degree, breaking ties by coordinate. Each binary decision excludes (0) or includes (1) that vertex. A CNF forbids incompatible pairs and all remaining free triples in arithmetic progression. A clique contains at most one selected position, so its OR records its exact contribution. A balanced totalizer asserts that at least 44 minus the number of pins are selected. The checked merge clauses and the existence of an extension for every assignment of the occupied leaves are formalized in `Totalizer.lean`. The Python translation to DIMACS is a separate implementation.

A small proof packed with the source verifies the tooling with Python 3.11 and Lean 4.33.1 (Lean Std only):

```sh
python3 encoding.py 11111 sample.cnf
lean --run Replay.lean sample.cnf sample-11111.lrat
```

This sample has 1,662 clauses and 141 replayed LRAT actions. CaDiCaL 2.1.2 reproduces the proof with `cadical -q --lrat sample.cnf regenerated.lrat` (exit status 20).

`ProgressionEncoding.lean` proves two additional links to the original mathematical problem. A union of required and selected points is progression-free exactly when its unit, pair, and remaining triple exclusions all hold. For a partition into conflict cliques, the number selected equals the number of occupied cliques.

## Complete independent LRAT replay for cube 7206 at target 44

The complete binary decision tree has 239 prefix-free leaves at depths 5 through 41. Lean Std accepted all 239 UNSAT certificates, totaling 19,763,003 LRAT actions over 1,003,837 clauses across the leaves. An independent pass regenerated every DIMACS digest and every recorded pin assignment from the published encoder. To reproduce the fixed cover, place CaDiCaL 2.1.2 and Lean 4.33.1 on PATH and run:

```sh
python3 replay.py
```

`manifest.json` records both SHA-256 digests, the pinned coordinates and the Lean replay report for every leaf. The script checks the prefix-free partition covers the root and verifies each regenerated certificate. It reports if CaDiCaL generated a different valid proof. Use `--path 11111` for a single leaf.


## Exact maximum 38

The target-39 generator visited 226,747,232 nodes. The independent verifier replayed the generated trace completely and reported an upper bound of 38. Together with the Lean-checked witness in this directory, this gives the exact maximum. The check streams its trace and keeps only the result record.

```sh
python3 stream.py root.pins --target 39
```

## Neighboring center patterns

With both nine-position boundary masks still 325, requiring just center positions 103, 105 and 110 suffices for the 43-point upper bound. All five other centers are free. The independent verifier accepted 66,014,171 nodes. Reflection gives the same bound for the mirrored requirement. Together these cover canonical IDs 7200, 7203, 7205 and 7206. The ten boundary exclusions follow from the eight boundary inclusions by `ForcedPins.lean`.

```sh
python3 stream.py 103-105-110.pins
python3 /path/to/original/generate.py | python3 family_coverage.py 103-105-110.pins
```

The original enumeration is linked above. `Reflection.lean` proves reflection preserves the interval, cardinality and the project's AP-free predicate.

## Verified family coverage

Each positive result below has a complete independent trace replay. Canonical IDs include reflected assignments. The first eight forced boundary positions and the interval are common to all rows.

| Pin file | Checked nodes | Canonical IDs |
| --- | ---: | --- |
| [103-104-110.pins](103-104-110.pins) | 63,266,897 | 7199, 7202, 7205, 7207 |
| [103-105-110.pins](103-105-110.pins) | 66,014,171 | 7200, 7203, 7205, 7206 |
| [103-106-110.pins](103-106-110.pins) | 75,378,588 | 7201, 7202, 7203, 7204 |

Together these checks exclude a 44-element set in 9 canonical cubes: 7199, 7200, 7201, 7202, 7203, 7204, 7205, 7206, 7207.

Each row can be reproduced with `python3 stream.py PIN_FILE`. The `.verified` files record the exact input, target and replay count. `CenterCover.lean` proves that the three center requirements 104, 105 and 106, their reflections, and the case with no intermediate center exhaust the family with 103 and 110 required.
