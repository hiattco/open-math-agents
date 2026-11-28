# A 43-point upper bound for cube 7206 of the 212-point problem

Every subset of {1,…,212} with the membership requirements below and no nontrivial three-term arithmetic progression has at most 43 elements. The requirements are cube 7206 (zero-based) in [Connor Anderson's enumeration](https://github.com/connoranderson/open-math-agents/tree/ecf21f63170a3651a147d808fb65230a2b28e128/research/erdos-142/r3-212-cover). The masks are (325, 325, 165). This result settles one of 7,316 canonical cubes. It gives neither an upper bound for every cube nor an exact value for this cube.

* Required: 1, 3, 7, 9, 103, 105, 108, 110, 204, 206, 210, 212.
* Excluded: 2, 4, 5, 6, 8, 104, 106, 107, 109, 205, 207, 208, 209, 211.

## Reproduce the exhaustive search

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
