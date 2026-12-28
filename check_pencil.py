"""Literal check of the pencil construction for K = GF(q), q = h^j, h a power of two.

Vertices: roots (u, v) with u = 0 or 1/u not in F, and leaves (r, y) with r, v, y, u in K.
F is a hyperplane of K over GF(h). Edges:
  root-leaf: v + y = u r;
  leaf-leaf: y + y' = m r r' for r, r' nonzero with 1/r, 1/r' in the same piece S_m,
             1/r + 1/r' in m F (automatic), unless 1/r + 1/r' lies in S_m and is the
             largest of the three labels 1/r, 1/r', 1/r + 1/r'.
The pieces are the h + 1 hyperplanes m F through a common space W of codimension 2; the
first one keeps W. The graph is written out, and girth at least 5 is checked by listing the
neighbours of neighbours of every vertex. The counts are compared with the closed forms.

Usage: check_pencil.py <k> <r>, for q = 2^k and h = 2^r with r | k and k >= 2 r. The table of
field polynomials covers k = 2, 3, 4, 6 and 8. The checks are assertions, so `python -O` is
refused.
"""

import sys
from fractions import Fraction

import numpy as np

POLY = {2: 0b111, 3: 0b1011, 4: 0b10011, 6: 0b1000011, 8: 0b100011101}


def tables(k):
    """Return the multiplication table and the inverses of GF(2^k) (inverse of 0 is 0)."""
    q = 1 << k
    a, b = np.meshgrid(np.arange(q), np.arange(q), indexing="ij")
    mul = np.zeros((q, q), dtype=np.int64)
    x = a.copy()
    for i in range(k):
        mul ^= np.where(b >> i & 1, x, 0)
        x <<= 1
        x = np.where(x >> k & 1, x ^ POLY[k], x)
    inv = np.zeros(q, dtype=np.int64)
    inv[1:] = np.argmax(mul[1:] == 1, axis=1)
    assert all(mul[c, inv[c]] == 1 for c in range(1, q))
    return mul, inv


def pencil(k, r, mul, inv):
    """Return F and the pieces as a dict from m to the set S_m of nonzero labels."""
    q, h = 1 << k, 1 << r

    def frob(c):
        for _ in range(r):
            c = int(mul[c, c])
        return c

    def trace(c):
        s = 0
        for _ in range(k // r):
            s, c = s ^ c, frob(c)
        return s

    hyper = {c for c in range(q) if trace(c) == 0}
    small = [c for c in range(q) if frob(c) == c]
    assert len(hyper) == q // h and len(small) == h
    theta = next(c for c in range(q) if frob(c) != c)
    pieces, taken = {}, {0}
    for c in [1] + [theta ^ s for s in small]:
        m = int(inv[c])
        s_m = {int(mul[m, f]) for f in hyper} - taken
        taken |= s_m
        pieces[m] = s_m
    assert taken == set(range(q)), "the pencil must cover K"
    return hyper, pieces


def build(k, r):
    """Return the adjacency lists; vertex (part, c, d) has index (part * q + c) * q + d."""
    q = 1 << k
    mul, inv = tables(k)
    hyper, pieces = pencil(k, r, mul, inv)
    adj = [[] for _ in range(2 * q * q)]

    def join(c1, c2, shift):
        for d in range(q):
            adj[c1 * q + d].append(c2 * q + (d ^ shift))
            if c1 != c2:
                adj[c2 * q + (d ^ shift)].append(c1 * q + d)

    roots = [u for u in range(q) if u == 0 or int(inv[u]) not in hyper]
    for u in roots:
        for x in range(q):
            join(u, q + x, int(mul[u, x]))
    for m, s_m in pieces.items():
        for x in s_m:
            for z in s_m:
                if x <= z and not (x ^ z in s_m and x ^ z > z):
                    c1, c2 = int(inv[x]), int(inv[z])
                    join(q + c1, q + c2, int(mul[m, mul[c1, c2]]))
    return q, [u * q + v for u in roots for v in range(q)] + list(range(q * q, 2 * q * q)), adj


def main():
    """Check the girth and compare the counts with the closed forms."""
    if not __debug__:
        sys.exit("the checks are assertions: run without -O")
    k, r = int(sys.argv[1]), int(sys.argv[2])
    if k not in POLY or r < 1 or k % r or k < 2 * r:
        sys.exit(f"unsupported k = {k}, r = {r}")
    q, vertices, adj = build(k, r)
    h = 1 << r
    present = set(vertices)
    for v in vertices:
        near = adj[v]
        far = [w for u in near for w in adj[u] if w != v]
        assert v not in near and len(near) == len(set(near)) and present.issuperset(near)
        assert len(far) == len(set(far)), ("four-cycle", v)
        assert not set(near) & set(far), ("triangle", v)
    n, e = len(vertices), sum(len(adj[v]) for v in vertices) // 2
    s, w = Fraction((h - 1) * q, h * h), Fraction(q, h * h)
    triples = Fraction((h - 1) * (h - 2), 6) * w * w
    top = Fraction(q, h) - 1
    e_formula = q * (q * (q - Fraction(q, h) + 1) + h * (s * s / 2 - triples)
                     + top * top / 2 - top * (top - 1) / 6)
    assert n == q * (2 * q - Fraction(q, h) + 1) and e == e_formula, (n, e, e_formula)
    print(f"q={q} h={h}: n={n} e={e} girth >= 5, closed forms agree, "
          f"e/(n/2)^1.5={e / (n / 2) ** 1.5:.8f}")


if __name__ == "__main__":
    main()
