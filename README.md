# Graphs without triangles and four-cycles: a larger constant for Erdős Problem 573

[Erdős Problem 573](https://www.erdosproblems.com/573), a question of Erdős and Simonovits, asks whether
ex(n; {C_3, C_4}) ~ (n/2)^{3/2}. Howe, Huffman, Kohlmeyer and Kruer
([hexagon:2611.00749v1](https://hexagonmath.org/2611.00749v1)) proved in November 2026 that it is not. This repository
gives a construction with a larger constant, and a Lean 4 proof of it.

**Theorem.** Let q = 4^j with j ≥ 2. There is a graph without triangles and four-cycles with n = q(7q + 4)/4 vertices
and q(317q² + 336q + 64)/384 edges. This is more than 317/(84√14) · (n/2)^{3/2} edges. Hence

limsup ex(n; {C_3, C_4}) / (n/2)^{3/2} ≥ 317/(84√14) = 1.0085930...

| Lower bound | Type | Source |
| --- | --- | --- |
| 1.0000452 | upper limit | Howe, Huffman, Kohlmeyer, Kruer, [hexagon:2611.00749v1](https://hexagonmath.org/2611.00749v1) |
| 1.0000968 | upper limit | L. Marshall, [Zenodo 24990980](https://doi.org/10.5281/zenodo.24990980) |
| 1.0007846 | **lower limit**, so for all large n | Z. L. Nagy, [arXiv:2612.27630](https://arxiv.org/abs/2612.27630) |
| 1.0011711 | upper limit | B. Quintero, [hexagon:2612.06828v1](https://hexagonmath.org/2612.06828v1) |
| 1.0085930 | upper limit | this repository |

## What this is not

- It is not the first negative answer to the problem. That is due to Howe, Huffman, Kohlmeyer and Kruer, and the general
  plan of the construction is theirs. [PROOF.md](PROOF.md) says which points differ.
- It is not a bound for every n. The orders are sparse (q is a power of 4), so Nagy's bound for the lower limit stands.
- It is not the exact constant, which is unknown.
- The table is the result of a search on 2026-12-28. It is not a proof of priority. If a source is missing, please
  open an issue.
- It is not peer reviewed. The construction, the text and the Lean proof were made with AI assistance and checked by
  AI reviewers. **No human mathematician has reviewed them.**

## Read

| File | Content |
| --- | --- |
| [PROOF.md](PROOF.md) | the construction and the full proof, about two pages |
| [check_pencil.py](check_pencil.py) | builds the graphs for small fields from the definition, checks girth and counts (needs numpy) |
| [Challenge.lean](Challenge.lean) | the formal statements only, with `sorry` as proof |
| [Solution.lean](Solution.lean) | the same statements with proofs |
| [Erdos573Pencil/](Erdos573Pencil/) | the Lean proof |
| [lean-check/](lean-check/) | scripts, logs and limits of the check of the Lean proof |

`python check_pencil.py 4 2` checks the graph for q = 16 (464 vertices, 3,608 edges), `python check_pencil.py 6 2` the
graph for q = 64 (7,232 vertices, 220,000 edges).

## The Lean proof

| Theorem in `Solution.lean` | Statement |
| --- | --- |
| `Erdos573.family_lower_bound` | the number of edges, with w = 4^i and q = 16w |
| `Erdos573.frequently_lower_bound` | ex(n; {C_3, C_4}) ≥ 317/(84√14) · (n/2)^{3/2} for infinitely many n |
| `Erdos573.limsup_lower_bound` | the bound for the upper limit, in the extended real numbers |
| `Erdos573.constant_gt` | 317/(84√14) > 1.0085 |

Checked on 2026-12-28 with Lean and Mathlib `v4.35.0-rc2`:

- `lake build` succeeds, and the four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`, which come with the toolchain, accept the
  exported proof, and reject a copy with one damaged proof.
- `lake comparator` accepts the statements and axioms. Its own kernel stage did not run, because the machine did not
  allow the sandbox that it needs.

To build: `lake exe cache get`, then `lake build`. The four `sorry` warnings come from `Challenge.lean` and are intended.

The Lean proof builds the same kind of graph as PROOF.md, with these changes:

- `f : K → k` is a nonzero linear map to the field `k` with 4 elements, and `c` is an element of `K` outside `k`. The
  hyperplanes are the kernels of `f` and of `x ↦ f ((c - a) * x)`. No trace form is needed.
- A root is `(t, v)` with `u = t⁻¹`, and a leaf is `(x, y)` with `r = x⁻¹`.
- The linear order is given by an injective rank `ρ : K → ℕ`.

| File in `Erdos573Pencil/` | Content |
| --- | --- |
| `Algebra.lean` | clearing denominators, pieces, multipliers |
| `Graph.lean` | the graph, no triangle, no four-cycle |
| `Counting.lean` | pairs of labels, deleted pairs |
| `Edges.lean` | degrees, numbers of vertices and edges |
| `Family.lean` | the finite fields, graphs on `Fin n`, the constant |

## License and sources

Apache License 2.0, see [LICENSE](LICENSE). The definition `cycleExtremalNumber` is the one of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/573.lean),
also used in [miraleung/formal-conjectures-proofs](https://github.com/miraleung/formal-conjectures-proofs/tree/main/erdos-573)
(both Apache License 2.0; Copyright 2026 The Formal Conjectures Authors and Mira Leung). The rest of the Lean code was written for this repository.

Author: Javier De Jesus.
