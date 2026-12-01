# HYM014 · Minimum number of noncongruent equal-perimeter rectangular tiles

*HY4*

## Problem

Determine the smallest integer $N\ge2$ for which a rectangle can be partitioned into $N$ rectangular tiles with pairwise disjoint interiors such that:

- the outer rectangle and every tile have positive integer side lengths;
- all tiles have the same perimeter;
- no two tiles are congruent, including after a rotation.

In particular, can such a nontrivial tiling use fewer than seven tiles, or is seven the minimum?

## Solution

**Answer: $\boxed{N=7}$.**  In particular, a nontrivial example with fewer than seven tiles cannot exist.  In fact the lower bound $N\ge 7$ below does not use integrality at all: it holds for positive real side lengths.  Integrality is used only in exhibiting the seven-tile example.

### Literature and logical dependencies

R. Nandakumar, *A Set of Questions in Combinatorial and Metric Geometry*, arXiv:1307.3472v5, Section 3, gives a rational seven-tile example and conjectures that fewer than seven are impossible.  The same problem was reposted at MathOverflow question 376870.  A related OEIS entry, A100664, counts equal-perimeter dissections of a **square**, allowing congruent pieces; that is a different problem and is not used here.

The only external ingredient used in the construction below is Nandakumar's list of rational dimensions; we give coordinates and verify it independently.  No external theorem is used in the lower bound.  The brief finite check in Lemma 2 is included as a complete, deterministic, standard-library program, together with a proof that its search is exhaustive.

---

### 1. Preliminaries

Call a rectangular dissection **reduced** if the union of two of its tiles is never a rectangle.

First, every rectangle in any dissection of a rectangle has sides parallel to those of the outer rectangle.  Indeed, form the graph whose vertices are the tiles and whose edges join two tiles sharing a non-degenerate line segment. This graph is connected: otherwise the union of one component and the union of the rest would be two nonempty closed sets whose intersection is finite (there are finitely many pairs of rectangles and no shared side segment), while a rectangle minus finitely many points is connected.  Some tile shares a positive segment with the outer boundary, hence is axis-parallel.  If an axis-parallel tile shares a side segment with another rectangle, the latter has a horizontal or vertical side too, so it is also axis-parallel.  Connectedness propagates this to all tiles.

Let

$$
\sigma=\frac12(\text{common perimeter})>0.
$$

Thus every tile with width $w$ and height $h$ satisfies $w+h=\sigma$.

**Lemma 1.** An admissible dissection is reduced.

**Proof.** If $A=[x_0,x_1]\times[y_0,y_1]$ and $B=[x_1,x_2]\times[y_0,y_1]$ have rectangular union, then their common height $h$ is the same. Equal semiperimeter gives their widths equal to $\sigma-h$, so $A\cong B$. The vertically stacked case is identical. $\square$

For the lower-bound argument suppose $2\le N\le6$ and derive a contradiction. Lemma 1 lets us restrict to reduced dissections.

### 2. A complete classification for at most six tiles

Let the distinct vertical coordinates in a dissection be

$$
0=X_0<X_1<\cdots<X_p=W
$$

and the distinct horizontal coordinates be

$$
0=Y_0<Y_1<\cdots<Y_q=H.
$$

A tile is then uniquely encoded by a quadruple $(a,b,c,d)$, meaning

$$
[X_a,X_c]\times[Y_b,Y_d],\qquad a<c,\ b<d.
$$

We call this its **rank pattern**.

We need only search $1\le p,q\le N$.  To prove $p\le N$, build a graph with vertices $X_0,\dots,X_p$, joining $X_i,X_j$ when some tile has those as its vertical sides. For an interior coordinate $X_j$, choose a point in the relative interior of a vertical tile edge lying on $x=X_j$. The horizontal cross-section through that point is a chain of tiles from $X_0$ to $X_p$ and contains $X_j$ as one of its division points. Hence $X_j$ is joined by a path to $X_0$. Thus the graph is connected. It has $p+1$ vertices and at most $N$ edges, so $p\le N$. The proof of $q\le N$ is the same.

The following standard-library program lists every reduced rank pattern. Its exhaustiveness follows from this observation: in a partial rank-grid dissection, take the first empty cell in bottom-to-top, left-to-right order. The tile containing it cannot extend left or down, so that cell must be its lower-left corner. Trying all possible widths and heights therefore produces every partition, with no ambiguity.

```python
from collections import Counter


def reduced_layouts(p, q, n):
    full = (1 << (p * q)) - 1

    def cell(x, y):
        return 1 << (y * p + x)

    def rectangular_pair(r, s):
        a, b, c, d = r
        e, f, g, h = s
        return (((a, c) == (e, g) and (d == f or b == h)) or
                ((b, d) == (f, h) and (c == e or a == g)))

    def rec(mask, blocks):
        k = len(blocks)
        if mask == full:
            if k != n:
                return
            used_x, used_y = set(), set()
            for a, b, c, d in blocks:
                used_x.update((a, c))
                used_y.update((b, d))
            if len(used_x) == p + 1 and len(used_y) == q + 1:
                yield tuple(blocks)
            return
        if k == n:
            return

        # The containing block necessarily starts at this lowest-leftmost
        # empty cell.
        z = ((~mask) & full)
        z = (z & -z).bit_length() - 1
        x0, y0 = z % p, z // p

        wmax = 0
        while x0 + wmax < p and not (mask & cell(x0 + wmax, y0)):
            wmax += 1
        for w in range(1, wmax + 1):
            add = 0
            for h in range(1, q - y0 + 1):
                row = 0
                for x in range(x0, x0 + w):
                    row |= cell(x, y0 + h - 1)
                if row & mask:
                    break
                add |= row
                r = (x0, y0, x0 + w, y0 + h)
                if not any(rectangular_pair(r, s) for s in blocks):
                    yield from rec(mask | add, blocks + [r])

    yield from rec(0, [])


def boundary_strip(r, p, q):
    a, b, c, d = r
    return ((a == 0 and c == p and (b == 0 or d == q)) or
            (b == 0 and d == q and (a == 0 or c == p)))


def all_reduced(n):
    ans = []
    for p in range(1, n + 1):
        for q in range(1, n + 1):
            ans.extend((p, q, L) for L in reduced_layouts(p, q, n))
    return ans


for n in range(2, 7):
    L = all_reduced(n)
    sizes = Counter((p, q) for p, q, _ in L)
    strips = sum(any(boundary_strip(r, p, q) for r in R)
                 for p, q, R in L)
    print(n, len(L), dict(sorted(sizes.items())), strips)
    if n in (5, 6):
        for p, q, R in L:
            print("  ", R)
```

The enumeration gives no reduced layout for $2\le N\le4$. For $N=5$ it gives two reflected $3\times3$ rank layouts. For $N=6$ it gives eight layouts, four of rank $3\times4$ and four of rank $4\times3$. Each of the eight contains a boundary strip that spans the full width or height.

**Lemma 2 (classification up to six).** For $N\le4$ there is no reduced dissection. With $N=5$, after reflection if necessary the dissection has the following form: for some

$$
0<u<v<W,\qquad 0<r<s<H,
$$

the five tiles are

$$
\begin{aligned}
A&=[0,u]\times[0,s],&
B&=[u,W]\times[0,r],\\
C&=[u,v]\times[r,s],&
D&=[v,W]\times[r,H],\\
E&=[0,v]\times[s,H].
\end{aligned}
\tag{2.1}
$$

With $N=6$, every reduced dissection has a tile occupying a whole strip along one side of the outer rectangle. $\square$

(The two $N=5$ patterns printed by the program are mirror images: the second is obtained from (2.1) by $x\mapsto W-x$.)

### 3. The five-piece pattern cannot be admissible

Assume $N=5$ and use the coordinates (2.1). Write $u>0$, $v>u$, $0<r<s$, etc., but do not otherwise prescribe their sizes. Equal semiperimeter gives

$$
\begin{aligned}
u+s&=\sigma,                         &\qquad(A)\\
W-u+r&=\sigma,                       &(B)\\
v-u+s-r&=\sigma,                     &(C)\\
W-v+H-r&=\sigma,                     &(D)\\
v+H-s&=\sigma.                       &(E)
\end{aligned}
\tag{3.1}
$$

From (A) and (B),

$$
s=\sigma-u,\qquad W=\sigma+u-r.
$$

Equation (E) gives

$$
H=2\sigma-u-v.
$$

Equation (D) now gives

$$
(\sigma+u-r)-v+(2\sigma-u-v)-r=\sigma,
$$

hence

$$
v+r=\sigma.
\tag{3.2}
$$

Equation (C) gives

$$
v-u+(\sigma-u)-r=\sigma,
$$

hence

$$
v-r=2u.
\tag{3.3}
$$

Solving (3.2)–(3.3),

$$
v=\frac{\sigma}{2}+u,\qquad r=\frac{\sigma}{2}-u.
$$

(The positivity conditions are $0<u<\sigma/2$.) Hence

$$
W=\frac{\sigma}{2}+2u,\quad
H=\frac{3\sigma}{2}-2u,\quad
s=\sigma-u.
$$

Now compute the tile dimensions:

$$
\begin{array}{c|c}
\text{tile}&\text{width}\times\text{height}\\ \hline
A&u\times(\sigma-u)\\
B&(\frac{\sigma}{2}+u)\times(\frac{\sigma}{2}-u)\\
C&\frac{\sigma}{2}\times\frac{\sigma}{2}\\
D&u\times(\sigma-u)\\
E&(\frac{\sigma}{2}+u)\times(\frac{\sigma}{2}-u).
\end{array}
\tag{3.4}
$$

Thus $A\cong D$ and $B\cong E$, contradicting pairwise noncongruence. Therefore $N=5$ is impossible.

For $N\le4$, Lemma 2 already gives impossibility. For $N=6$, Lemma 2 gives a boundary strip. Delete that strip. The remaining five tiles tile a smaller positive rectangle, still have equal perimeter, and are still reduced; hence by Lemma 2 they form the wheel (2.1), and the calculation above gives a congruent pair. This contradiction rules out $N=6$.

Therefore every admissible dissection, even with arbitrary positive real side lengths, satisfies

$$
N\ge7.
\tag{3.5}
$$

### 4. A seven-tile integer construction

Nandakumar's rational dimensions, doubled, give the following seven integer rectangles:

$$
31\times8,\quad12\times27,\quad5\times34,\quad
11\times28,\quad20\times19,\quad32\times7,\quad37\times2.
\tag{4.1}
$$

Every one has semiperimeter $39$, hence perimeter $78$. Their unordered side pairs are

$$
(8,31),(12,27),(5,34),(11,28),(19,20),(7,32),(2,37),
$$

so the smaller sides are $2,5,7,8,11,12,19$; in particular no two are congruent, even after rotation.

Place them in the rectangle $[0,48]\times[0,36]$ as follows:

| tile | lower-left corner | width $\times$ height |
|---|---:|---:|
| $T_1$ | $(0,0)$ | $31\times8$ |
| $T_2$ | $(31,0)$ | $12\times27$ |
| $T_3$ | $(43,0)$ | $5\times34$ |
| $T_4$ | $(0,8)$ | $11\times28$ |
| $T_5$ | $(11,8)$ | $20\times19$ |
| $T_6$ | $(11,27)$ | $32\times7$ |
| $T_7$ | $(11,34)$ | $37\times2$ |

For completeness, the horizontal sections are

$$
\begin{array}{c|l}
0<y<8 &[0,31],[31,43],[43,48],\\
8<y<27&[0,11],[11,31],[31,43],[43,48],\\
27<y<34&[0,11],[11,43],[43,48],\\
34<y<36&[0,11],[11,48].
\end{array}
$$

These intervals tile $[0,48]$ at every relevant height, so the rectangles have pairwise disjoint interiors and cover the full $48\times36$ rectangle. All dimensions, including those of the outer rectangle, are positive integers.

Together with (3.5), the construction proves

$$
\boxed{N_{\min}=7}.
$$

Thus seven is indeed the minimum; no configuration with $2,3,4,5$, or $6$ tiles exists.

## Source

R. Nandakumar, *A variant of the Mondrian problem*, **MathOverflow, 19 November 2020**, numbered question 1, restricted here to the part asking for fewer than seven tiles.

Earlier formulation: R. Nandakumar, *A Set of Questions in Combinatorial and Metric Geometry*, **arXiv:1307.3472v5**, §3, “On ‘Rectangling Rectangles’,” pp. 4–5.

[MathOverflow question](https://mathoverflow.net/questions/376870/a-variant-of-the-mondrian-problem) · [arXiv:1307.3472v5](https://arxiv.org/abs/1307.3472v5)
