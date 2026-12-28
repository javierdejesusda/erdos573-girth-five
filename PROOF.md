# A larger constant for graphs without triangles and four-cycles

Status: 2026-12-28. The theorem, the bound for every q and the limit statement are proved in Lean 4 (see [README.md](README.md)). The text below was written with AI assistance and checked by AI reviewers. No human mathematician has reviewed it.

## Result

**Theorem.** Let q = 4^j with j ≥ 2. There is a graph without triangles and four-cycles with

- n = q(7q + 4)/4 vertices and
- e = q(317q² + 336q + 64)/384 edges.

Hence

limsup ex(n, {C3, C4}) / (n/2)^{3/2} ≥ (317/384)(8/7)^{3/2} = 317/(84√14) = 1.0085930...

The square of the constant is 100489/98784. The bound also holds without a limit: e ≥ 317/(84√14) · (n/2)^{3/2} for each of these graphs (see Counting).

**Earlier bounds.** Erdős and Simonovits asked whether the limit is 1 (Erdős Problem 573). Howe, Huffman, Kohlmeyer and Kruer ([hexagon:2611.00749v1](https://hexagonmath.org/2611.00749v1)) proved that it is not, with 1.0000452143... L. Marshall ([Zenodo 24990980](https://doi.org/10.5281/zenodo.24990980)) changed one set in their construction and got 1.0000968323... Z. L. Nagy ([arXiv:2612.27630](https://arxiv.org/abs/2612.27630), Theorem 1.3) proved a stronger kind of statement: the lower limit is at least (164/175)(70/67)^{3/2} = 1.0007846956..., so every smaller constant works for all large n. B. Quintero ([hexagon:2612.06828v1](https://hexagonmath.org/2612.06828v1), Theorem 1) proved that the upper limit is at least (6032412800/6018307841)^{1/2} = 1.0011711518... This is the largest earlier bound that we found (search of 2026-12-28; not a proof of priority).

**What is new here.** The general plan is that of Howe, Huffman, Kohlmeyer and Kruer: a root part joined to all leaves, leaves grouped in pieces with extra edges inside, and a linear condition on reciprocals that removes the roots in conflict. Quintero already groups the reciprocal labels by the directions of a plane over a prime field of odd order, so a partition by directions is not new. There, each direction is split into a half and its negative, the edges inside a direction are bipartite, and the condition on the roots uses a few values on one line. We know of no earlier use of the following three points for this problem.

1. The field has characteristic 2. A leaf part can then be joined to itself, and does not have to be split into two halves.
2. Triangles inside a piece are allowed to arise and are then destroyed by deleting one edge from each.
3. The pieces are whole hyperplanes through a common subspace, over the field with 4 elements. One of them keeps the common subspace.

## Construction

K is the field with q = 4^j elements, j ≥ 2, seen as a vector space over the field with 4 elements. Fix a subspace W of codimension 2. Exactly five hyperplanes H_0, ..., H_4 contain W. They cover K, and any two of them meet in W. Put F = H_0.

Every hyperplane is the kernel of x ↦ Tr(cx) for some c ≠ 0, with Tr the trace to the field with 4 elements. So every hyperplane is a multiple of F: H_i = m_i F with m_i in K, m_i ≠ 0, and m_0 = 1.

Put S_0 = F \ {0} and S_i = H_i \ W for i = 1, ..., 4. These five sets partition K \ {0}, and S_i ⊂ m_i F.

Fix a linear order on K.

**Vertices.** There are two disjoint classes.

- Roots (u, v) with v in K and u in U, where U = {0} ∪ {u in K : u ≠ 0 and 1/u is not in F}.
- Leaves (r, y) with r and y in K.

**Edges.**

- A root (u, v) and a leaf (r, y) are adjacent if v + y = ur.
- Two different leaves (r, y) and (r', y') are adjacent if r and r' are not 0, the labels x = 1/r and x' = 1/r' lie in the same S_i, y + y' = m_i r r', and the pair {x, x'} is not deleted. The case r = r' is allowed.
- A pair {x, x'} with x ≠ x' in S_i is deleted if x + x' lies in S_i and is larger than x and x' in the fixed order.

Two roots are never adjacent. The relation is symmetric. If r = r', then y + y' = m_i r² ≠ 0, so no vertex is adjacent to itself.

## There is no triangle

At most one vertex of a triangle is a root.

*One root (u, v), leaves (r, y) and (r', y') in piece i.* Adding the two root equations gives y + y' = u(r + r'). Also y + y' = m_i r r'. Multiply by x x': u(x + x') = m_i. So u ≠ 0 and 1/u = (x + x')/m_i. Both x and x' lie in m_i F, so 1/u lies in F. This contradicts the choice of U.

*Three leaves.* They lie in one piece i. Adding the three equations gives r r' + r' r'' + r'' r = 0. Multiply by x x' x'': x + x' + x'' = 0. The labels are not 0, so they are three different elements of S_i, and each is the sum of the other two. The two smaller ones form a deleted pair. This is a contradiction.

## There is no four-cycle

Two roots in a four-cycle are opposite, so there are at most two.

*Two roots (u, v) and (u', v') with common neighbours (r, y) and (r', y').* Then v + v' = (u + u')r = (u + u')r'. If u = u', then v = v' and the roots are equal. So r = r', then y = ur + v = y', and the leaves are equal.

*One root (u, v), opposite to a leaf (s, z), with common neighbours (r, y) and (r', y').* The three leaves lie in one piece i. The root gives y + y' = u(r + r') and the leaf gives y + y' = m_i s(r + r'). If r = r', then y = y' and the two neighbours are equal. So u = m_i s ≠ 0, and 1/u = (1/s)/m_i lies in F because 1/s lies in S_i ⊂ m_i F. This contradicts the choice of U.

*Four leaves (r_1, y_1), ..., (r_4, y_4) in this cyclic order.* They lie in one piece i. The first and third vertex have the common neighbours 2 and 4, so y_1 + y_3 = m_i r_2 (r_1 + r_3) = m_i r_4 (r_1 + r_3). If r_1 = r_3, then y_1 = y_3 and these vertices are equal. So r_2 = r_4, then y_2 = y_4, and the other two vertices are equal.

## Counting

**Vertices.** The nonzero u with 1/u in F are q/4 − 1 in number. So |U| = 3q/4 + 1, and n = q(3q/4 + 1) + q² = q(7q + 4)/4.

**Root edges.** Each pair of u in U and r in K gives q edges. Together: q²(3q/4 + 1).

**Inner edges of piece i.** Put s = |S_i|, and let T be the number of triples {x, x', x''} in S_i with sum 0. A pair of different labels that is not deleted gives q edges. A label with itself gives q/2 edges. Two elements determine the third element of a triple, so different triples have different deleted pairs, and there are T deleted pairs. The number of edges is

q (s(s − 1)/2 − T) + qs/2 = q (s²/2 − T).

*i = 1, ..., 4.* Put w = |W| = q/16. Then s = 3w. The set S_i consists of the three nonzero classes of H_i/W, a group with 4 elements. For x and x' in S_i, the sum lies in S_i exactly when the classes differ. This gives 3w · 2w ordered pairs, and each triple comes from 6 of them, so T = w². The piece has q(9/2 − 1)w² = 7qw²/2 edges. The four pieces have 14qw² = 7q³/128 edges.

*i = 0.* Here s = q/4 − 1. For x ≠ x' in F \ {0}, the sum is in F \ {0}. So T = s(s − 1)/6, and the piece has q(s²/2 − s(s − 1)/6) = qs(2s + 1)/6 = q(q − 4)(q − 2)/48 edges.

**Total.** e/q = 3q²/4 + q + 7q²/128 + (q² − 6q + 8)/48 = (317q² + 336q + 64)/384.

As j grows, e/q³ tends to 317/384 and n/(2q²) tends to 7/8. This gives the constant.

**Every q.** Put q = 16w. Then e = (10144w³ + 672w² + 8w)/3 and n/2 = 8w(28w + 1), and

e² − (100489/98784)(n/2)³ = (2028800/7)w⁵ + (10786624/441)w⁴ + (2080112/3087)w³ + (64/9)w² > 0.

So the ratio e/(n/2)^{3/2} is above the constant for every q, and tends to it from above.

## Remarks

- The bound is for the upper limit, along n = q(7q + 4)/4. The values of q are powers of 4, so nothing is claimed for the lower limit, where Nagy's bound stands.
- The same construction works over the field with h = 2^r elements for q = h^j with j ≥ 2, with h + 1 hyperplanes. The limits are 0.99433 for h = 2, 1.00859 for h = 4, 1.00733 for h = 8 and 1.00444 for h = 16. With g = 1/h the limit is R(g) = (1 − 2g/3 − g²/6 + g³/6)/(1 − g/2)^{3/2}, and R'(g) = (2 − 12g + 13g² − 3g³)/(24(1 − g/2)^{5/2}) is positive for 0 < g ≤ 1/8. So h = 8 is the best among h ≥ 8, and h = 4 is the best choice in this family. The graph has n = q(2q − q/h + 1) vertices and e = q²(q − q/h + 1) + (h − 1)(2h − 1)q³/(6h³) + q(q/h − 1)(2q/h − 1)/6 edges.
- If hyperplanes of density g could tile the labels perfectly, the constant would be (1 − 2g/3)/(1 − g/2)^{3/2}, which is largest at g = 1/2, with the value 16/(9√3) = 1.02640... This is not an upper bound for the problem.
- We do not know whether a different pattern gives a larger constant.

## Checks

[check_pencil.py](check_pencil.py) writes the graph out from the definition and lists the neighbours of the neighbours of every vertex. It uses no lemma from above.

| q | h | vertices | edges | e/(n/2)^{3/2} |
| --- | --- | --- | --- | --- |
| 16 | 4 | 464 | 3,608 | 1.02102 |
| 64 | 8 | 7,744 | 243,552 | 1.01085 |

The field with 64 elements contains the field with 4 elements, so q = 64 and h = 4 is in the family of the theorem: 7,232 vertices, 220,000 edges, 1.01177. All these graphs have girth at least 5, and the counts agree with the formulas (for h = 8, with the formulas for general h in the remarks).
