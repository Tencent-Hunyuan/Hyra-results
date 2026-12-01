# HYM024 · Equality in the totally separable Oler inequality

*HY4*

## Problem

Let $K=-K\subset\mathbb R^2$ be a convex body with nonempty interior. Let $\{x_i+K\}_{i=1}^n$ be a totally separable packing: the translates have pairwise disjoint interiors, and every pair can be separated by a line avoiding the interiors of all packing members. Set $X=\{x_1,\ldots,x_n\}$.

Let $\Pi$ be a permissible closed polygonal curve with vertices in $X$, and assume that $X\subseteq\Pi^*$. Here permissible means a vertexwise limit of simple closed polygons with the same number of listed vertices; $\Pi^*$ is the curve together with its interior, interpreted through the limiting interiors of those simple polygons as in the source.

Let $\square(K)$ be a minimum-area parallelogram circumscribed about $K$. Let $M_K(\Pi)$ be the polygonal length measured in the norm with unit ball $K$, counting each edge along the listed traversal.

Characterize all equality cases in

$$
\frac{\operatorname{area}(\Pi^*)}{\operatorname{area}(\square(K))}
+\frac{M_K(\Pi)}4+1\ge n.
$$

The convention for permissible polygons and their limiting interiors is Definition 2 and Remark 1 of Károly Bezdek and Zsolt Lángi, *Bounds for totally separable translative packings in the plane*, arXiv:1710.06886v1, §1; the equality question is Problem 1 in §7: https://arxiv.org/pdf/1710.06886v1.

## Solution

### 0. Result

Throughout, $\|\cdot\|$ denotes $\|\cdot\|_K$.  For a line $L$, let

$$
L_+\cup L_-=\partial(L+K),
$$

the two lines at $K$-distance $1$ from $L$.

We use the following convention.  A listed polygonal curve may be
subdivided by inserting extra points on its edges, and consecutive
subdivisions may be deleted again.  This does not change the trace, the
limiting interior in the sense of Definition 2 and Remark 1 of
Bezdek–Lángi, or $M_K$.  Thus two polygonal curves differing by such
subdivisions are identified below.  This convention is needed only because
a point of $X$ lying on an edge of $\Pi$ need not be one of the listed
vertices.

For a line $L$, let $P_L$ be a parallelogram of smallest area among all
circumscribed parallelograms of $K$ having a side parallel to $L$.  We
call $L$ a **$\square(K)$-direction** if

$$
\operatorname{area}(P_L)=\operatorname{area}(\square(K)).
$$

We shall define a class $\mathscr E(K)$ of configurations inductively.
The answer is:

> **Theorem.** Under the hypotheses of the problem,
>
> $$
> \frac{\operatorname{area}(\Pi^*)}{\operatorname{area}(\square(K))}
> +\frac{M_K(\Pi)}4+1=n
> $$
>
> **if and only if** $(\{x_i+K\},\Pi)$, up to subdivision of edges, belongs
> to $\mathscr E(K)$.

The class $\mathscr E(K)$ is described in Definition 5.  In words, these
are exactly the configurations obtained from one-point configurations by
iterating the following operation.  Take several already constructed
pieces lying in the two closed half-planes bounded by $L_+$ and $L_-$,
where $L$ avoids all interiors.  Join them along a tree of “windows”
on $L_+$ and $L_-$.  A window of positive length is allowed only when
$L$ is a $\square(K)$-direction; its two crossing sides have $K$-length
$2$.  A window of zero length is just a doubled contact segment and may
use any contact direction.  Conversely, the proof shows that every equality
case is reduced by any Bezdek–Lángi separating cut to smaller equality
cases, and the equality conditions force precisely the reverse of this
operation.

This includes properly the examples mentioned in Remark 2 of the source:
sausages, complete lattice polygons with sides parallel to a chosen
$\square(K)$, and their concatenations at common centers.  It also
includes the extra flat-side examples that caused Problem 1 to be open,
e.g. if $K$ is a parallelogram, a triangle with vertices
$0,2u,2u+2v$, where $2u,2v$ are the side vectors of $\square(K)$.

---

### 1. Two elementary facts about $P_L$

#### Lemma 1

After translating coordinates when necessary, let $L$ be a line through
the origin, parallel to a vector $e\in\partial K$, $\|e\|=1$.  There is a
linear functional $\varphi$ with
$\varphi(e)=1$ and $h_K(\varphi)=1$.  If $\psi$ is any functional with
$\ker\psi=L$ and $h_K(\psi)=1$, then

$$
P_L=\{z:\ |\varphi(z)|\le 1,\ |\psi(z)|\le 1\}
$$

is a minimum-area circumscribed parallelogram with a side parallel to
$L$.  Moreover, after applying the affine map $z\mapsto
(\varphi(z),\psi(z))$, $P_L$ becomes $[-1,1]^2$, $L$ becomes the
horizontal axis, and for $p,q\in L$

$$
|p-q|=|p-q|_K=\|p-q\|.
$$

#### Proof

Since $e\in\partial K$, choose a supporting functional $\varphi$ at $e$,
normalized by $\varphi(e)=1$.  Then $h_K(\varphi)=\varphi(e)=1$.  Any
functional $\varphi'$ satisfying $\varphi'(e)=1$ equals
$\varphi+\lambda\psi$, because the functionals with kernel $L$ are
one-dimensional.  Hence $\det(\varphi',\psi)=\det(\varphi,\psi)$, and
$h_K(\varphi')\ge \varphi'(e)=1$.  A parallelogram with sides parallel to
$L$ is, after scaling $\psi$, of the form
$\{|\psi|\le1,\ |\varphi'|\le a\}$; its area is proportional to $a$.
Thus the minimum is attained for $a=1$, as claimed.  The affine statement
is immediate.  On the image of $L$, the unit vector $e$ maps to
$(1,0)\in\partial TK$, so normed and Euclidean lengths agree there. $\square$

We shall use this normalization whenever a line $L$ is fixed.

#### Lemma 2 (removing auxiliary vertices on a supporting line)

Let $U_k$ be filled simple polygons in closed half-planes, with a bounded number of vertices. Mark finitely many points of each $U_k$, using the same finite set of labels throughout the sequence. Assume that the marked points converge, that every vertex except the auxiliary ones is marked, and that every auxiliary vertex lies on the bounding line of the half-plane. Suppose the boundary listings converge vertexwise to a permissible polygon $\Gamma'$. Then there is a permissible polygon $\Gamma$ with vertices among the limiting marked points, containing all of them in $\Gamma^*$, such that

$$
\Gamma^*\subseteq\Gamma^{\prime *},\qquad
\operatorname{area}(\Gamma^*)\le\operatorname{area}(\Gamma^{\prime *}),
\qquad M_K(\Gamma)\le M_K(\Gamma').
$$

If both numerical inequalities are equalities, the two limiting boundary listings agree up to subdivision and consecutive repetitions of a point.

#### Proof

Consider one auxiliary vertex $v$ of a simple polygon and its neighbors $s,t$. Insert marked points on boundary edges in the listing first. The interior angle at $v$ is at most $\pi$, since $v$ is on a supporting line. A straight angle only requires deleting a subdivision. Otherwise set $T=\operatorname{conv}\{s,v,t\}$, and let $B$ be the convex hull of $s,t$ and all the other vertices and marked points in $T$. Replace $s,v,t$ by the boundary chain of $B$ from $s$ to $t$ facing $v$. For $B=[s,t]$ take the segment itself.

This cuts off the part of $T$ between the old and new paths. Its interior is inside the polygon and contains no marked point. Indeed, any other boundary edge clipped to $T$ has endpoints among its own vertices in $T$ or on $[s,t]$, because it cannot cross the two incident boundary edges. The clipped segment therefore lies in $B$. The removed area is $\operatorname{area}(T)-\operatorname{area}(B)$. The decrease in length is the difference of the normed perimeters of $T$ and $B$, counting a segment twice. This difference is nonnegative. Successive half-plane cuts from $T$ to the convex polygon $B$ replace boundary arcs by chords, so the triangle inequality gives perimeter monotonicity.

The two neighbors are the only possible auxiliary points on the new chain. In a nondegenerate triangle its intersection with the supporting line is $v$ or an incident boundary side, whose interior has no other listed point. Thus each new intermediate vertex comes from a marked point or an already retained nonauxiliary vertex. If the new chain touches another boundary edge, approximate it on the side of $v$ to keep the polygon simple. In detail, move its intermediate corners a sufficiently small fraction of the way towards $v$, keeping $s,t$ fixed. Their rays from $v$ retain their order and the open chain runs in the cut-off region. For a straight chain requiring a perturbation, insert one bend in that region arbitrarily close to a nonauxiliary endpoint, which exists at a nonstraight angle. These perturbations leave the marked points in the filled polygon. Any new corners carry the limiting labels of the points they approximate.

Repeat for all auxiliary vertices, with perturbations tending to zero as $k\to\infty$. The number of steps is bounded by the original number of auxiliary vertices. At each step the new chain uses at most the current number of vertices plus marked points and one bend, so the total number of vertices is bounded independently of $k$. Pass to a subsequence with fixed listings of labels and convergent vertices at every step. The final listing defines a permissible polygon with the asserted vertex and containment properties. Polygonal lengths converge edge by edge, and areas converge by the shoelace formula with positive orientation. Off the limiting trace the winding number is stable, which identifies the filled limits with the interiors in the question.

If the final area and perimeter equal the initial ones, each limiting cut has zero area loss and zero length loss. For a nondegenerate limiting triangle, the included convex hull has its full area and hence equals the triangle. Its facing boundary then follows $s,v,t$. If the limiting triangle is a segment, equality of perimeters gives the same full segment for the limiting hull. A convex polygonal boundary collapsing onto a segment traverses it monotonically in each direction between its two extremes: for example, project each approximating boundary onto that line and use the two monotone chains between its extreme projections. Removing the traversal of the chord $[t,s]$ leaves exactly the path $s,v,t$ up to subdivision, including a possible reversal at $v$. A one-point limit is immediate. Passing back through the finitely many cuts proves the assertion about boundary listings. $\square$


---

### 2. The amalgamation operation

We work with listed polygonal curves up to subdivision.  A **marked side
occurrence** on a curve $\Gamma$ means one of its listed edges, after a
possible subdivision; it may be a degenerate edge consisting of one point.

Fix a line $L$, avoiding all interiors $x_i+\operatorname{int}K$, and
choose $L_+,L_-$.  We describe an allowed operation.

Let $\Gamma_1,\dots,\Gamma_m$ be already constructed permissible curves
with pairwise disjoint center sets $X_1,\dots,X_m$, and suppose

$$
\Gamma_j^*\subset H_j,
$$

where $H_j$ is one of the two closed half-planes bounded by $L_+$ or
$L_-$.  Thus each $\Gamma_j$ is assigned a sign $+$ or $-$.

Choose marked side occurrences

$$
I_{j,t}\subset L_{\sigma_j}\cap \Gamma_j
$$

for $t=1,\dots,r$, such that:

1. **Tree condition.** Each $t$ joins a $+$-piece and a $-$-piece.
   The graph with vertices $\{1,\dots,m\}$ and edges $\{t\}$ is a tree.
   In particular

   $$
   r=m-1. \tag{A1}
   $$

   Use the cyclic order of the marked occurrences on each $\Gamma_j$. Condition 4 requires that the result be a single permissible closed curve.

2. **Coherent windows.** Normalize as in Lemma 1 so that $L=\mathbb
   R\times\{0\}$, $L_\pm=\mathbb R\times\{\pm1\}$.  For each $t$,
   let the two marked occurrences be

   $$
   I_t^+=[a_t^+,b_t^+],\qquad I_t^-=[a_t^-,b_t^-],
   $$

   labelled so that, writing the endpoint coordinates relative to the left endpoint $p_t=(x_t,0)$ of this particular interval on $L$ (add $x_t$ to all four first coordinates in global coordinates),

   $$
   a_t^+=(\alpha_t,1),\quad a_t^-=(-\alpha_t,-1),\quad
   b_t^+=(d_t+\beta_t,1),\quad b_t^-=(d_t-\beta_t,-1),
   $$

   with $d_t\ge0$ and

   $$
   d_t\ge |\beta_t-\alpha_t|. \tag{A2}
   $$

   Assume also, in these coordinates, that

   $$
   (\alpha_t,1),\,(\beta_t,1)\in\partial K. \tag{A2'}
   $$

   The midpoints of $[a_t^+,a_t^-]$ and $[b_t^+,b_t^-]$ are
   $p_t,q_t\in L$, and (A2$^\prime$) says precisely that the two crossing
   segments have $K$-length $2$.
   The intervals $[p_t,q_t]\subset L$ are required to have pairwise
   disjoint interiors.  Put

   $$
   d_t=\|p_t-q_t\|,\qquad D=\sum_{t=1}^r d_t.
   $$

3. **Direction condition.** If $D>0$, then $L$ is a
   $\square(K)$-direction; if $D=0$, no condition on $P_L$ is imposed:

   $$
   D>0\ \Longrightarrow\ 
   \operatorname{area}(P_L)=\operatorname{area}(\square(K)). \tag{A3}
   $$

   When $D=0$, (A2) forces all marked occurrences to be single points;
   the corresponding strips are doubled contact segments.

4. **Splicing.** Delete the marked occurrences from the listings of the
   $\Gamma_j$'s and, for each $t$, insert the two crossing segments
   $[a_t^+,a_t^-]$ and $[b_t^+,b_t^-]$ with the order induced by the
   curve.  We require that the resulting listed curve $\Pi$ is
   permissible and that its limiting interior is

   $$
   \Pi^*=\bigcup_{j=1}^m \Gamma_j^*
   \cup\bigcup_{t=1}^r Q_t,
   $$

   where

   $$
   Q_t=\operatorname{conv}\{a_t^+,a_t^-,b_t^-,b_t^+\}.
   $$

   The interiors in this union are disjoint in area.  Finally, set
   $X=\bigcup_jX_j$, and require that $\{x+K:x\in X\}$ is totally
   separable.

If these requirements hold, we say that $(X,\Pi)$ is obtained from
$(X_j,\Gamma_j)$ by an **admissible $L$-amalgamation**.

#### Definition 5

$\mathscr E(K)$ is the smallest class, closed under subdivision equivalence,
such that:

* every one-center configuration $(\{x\},\Pi)$, $\Pi$ degenerate at
  $x$, belongs to $\mathscr E(K)$;
* if $(X_j,\Gamma_j)\in\mathscr E(K)$ and an admissible $L$-amalgamation
  produces $(X,\Pi)$, then $(X,\Pi)\in\mathscr E(K)$.

---

### 3. Sufficiency

Assume $(X,\Pi)\in\mathscr E(K)$.  We prove by induction on the construction
that equality holds.

For one center, $\operatorname{area}(\Pi^*)=0$, $M_K(\Pi)=0$, so the left
side is $1=n$.

Now suppose $(X,\Pi)$ is obtained by an admissible $L$-amalgamation from
smaller extremal configurations $(X_j,\Gamma_j)$, $j=1,\dots,m$.  Write

$$
F(\Gamma)=\frac{\operatorname{area}(\Gamma^*)}
{\operatorname{area}(\square(K))}+\frac{M_K(\Gamma)}4+1.
$$

By induction, $F(\Gamma_j)=|X_j|$.

First suppose $D>0$.  Then $L$ is a $\square(K)$-direction.  By Lemma 1
we may normalize so that $P_L=[-1,1]^2$, hence
$\operatorname{area}(\square(K))=4$.  For the $t$-th window, direct
computation gives

$$
\operatorname{area}(Q_t)=2d_t.
$$

Because of (A2),

$$
M_K(I_t^+)+M_K(I_t^-)
=(d_t+\beta_t-\alpha_t)+(d_t-\beta_t+\alpha_t)=2d_t,
$$

while the two inserted crossing segments have total $K$-length $4$.
Therefore, if

$$
A_j=\operatorname{area}(\Gamma_j^*),\quad M_j=M_K(\Gamma_j),
$$

then

$$
\operatorname{area}(\Pi^*)=\sum_jA_j+2D,
$$

and

$$
M_K(\Pi)=\sum_jM_j-2D+4r.
$$

Using (A1),

$$
\begin{aligned}
F(\Pi)
&=\frac{\sum_jA_j+2D}{4}
 +\frac{\sum_jM_j-2D+4r}{4}+1\\
&=\sum_j\left(\frac{A_j}{4}+\frac{M_j}{4}\right)+r+1\\
&=\sum_j(F(\Gamma_j)-1)+r+1\\
&=\sum_j|X_j|-m+r+1=\sum_j|X_j|=|X|.
\end{aligned}
$$

If $D=0$, no affine normalization of area is needed.  All windows are
degenerate and contribute area $0$.  Each contributes two crossing
segments, both of $K$-length $2$, and deletes two zero-length marked
occurrences.  Hence

$$
\operatorname{area}(\Pi^*)=\sum_jA_j,\qquad
M_K(\Pi)=\sum_jM_j+4r.
$$

Again by (A1),

$$
F(\Pi)=\sum_j(F(\Gamma_j)-1)+r+1=|X|.
$$

Thus every member of $\mathscr E(K)$ is an equality case.

---

### 4. Necessity

Now assume equality holds:

$$
F(\Pi)=n. \tag{E}
$$

We prove $(\{x_i+K\},\Pi)\in\mathscr E(K)$ by induction on $n$.  The case
$n=1$ is the base of Definition 5.

Assume $n>1$.  Choose any line $L$ given by total separability which
separates two packing members and avoids all interiors.  Then no center lies
on $L$, and the two closed half-planes bounded by $L$ contain nonempty
subsets of $X$.

Normalize as in Lemma 1 with $L$ horizontal.  Let $L_\pm$ be the two
boundary lines of $L+K$.  Since $L$ contains no vertex of $\Pi$, the
listed curve has an even number of crossings with $L$.  Using the simple
polygons converging to $\Pi$ in Definition 2, group the crossings into
$r$ ordered pairs

$$
[p_t,q_t]\subset L,\qquad t=1,\dots,r,
$$

allowing $p_t=q_t$; these are precisely the limiting intervals in which
the approximating interiors meet $L$.  Put

$$
d_t=\|p_t-q_t\|,\qquad D=\sum_t d_t.
$$

The intervals $[p_t,q_t]$ have pairwise disjoint interiors.

Use the approximating simple polygons to keep different occurrences of a touching edge distinct. Orient them positively and mark all their vertices by their limiting centers. For each $x\in X$ also mark a point of the filled approximating polygon tending to $x$, which exists by the definition of $\Pi^*$. Write $y=\pm1$ for the two bounding lines of the strip. In the $k$-th approximation clip at $y=\pm(1-\delta_k)$, where $\delta_k\downarrow0$ is chosen larger than all vertical errors of marked points and vertices. Thus every marked point is strictly outside the open strip and each crossing edge runs straight across it. Choose a subsequence on which all crossing orders and component incidences are fixed.

In each simple polygon the portions between these two lines are trapezoids, one for each interior interval on $L$. Each outside component is a filled simple polygon. Indeed the levels contain no vertices, and a bounded complementary component of an outside piece would have to be a hole of the original polygon: the other half-plane connects to infinity. Each piece contains an original vertex on the boundary arc between two successive crossings. The incidence graph, with one edge per trapezoid joining its two outside pieces, is connected because gluing the pieces and the trapezoids recovers the original disk.

Denote the limiting outside listings by $\Gamma'_j$, $1\le j\le m$, and let $X_j$ be the set of distinct limiting center labels in that piece. These sets cover $X$. They are nonempty and each has fewer than $n$ centers, since the opposite half-plane contains a center. At this stage a label may occur in different pieces. Areas of the pieces and trapezoids add in each approximating polygon and converge. The union of their filled limits is $\Pi^*$: off the finite limiting traces this follows from stability of winding numbers, and points of the traces are limits of boundary points. Distinct limiting pieces have disjoint interiors in area by the same winding-number argument. In particular, a collapsed interval contributes its two edge occurrences and zero area.

Apply Lemma 2 separately to each outside piece. Its only auxiliary vertices are the intersections with the clipping line. We obtain $\Gamma_j$ with vertices in $X_j$, with $X_j\subseteq\Gamma_j^*$, and with

$$
\operatorname{area}(\Gamma_j^*)\le
\operatorname{area}(\Gamma_j^{\prime *}),\qquad
M_K(\Gamma_j)\le M_K(\Gamma_j'). \tag{R}
$$

This permits several windows on the same piece and retains their separate side occurrences if both inequalities are equalities.


We record two elementary identities.  First,

$$
\operatorname{area}(\Pi^*)
=
\sum_j\operatorname{area}(\Gamma_j^{\prime *})+2D. \tag{1}
$$

Indeed, after the normalization of Lemma 1, the part of $\Pi^*$ between
$L_+$ and $L_-$ corresponding to the $t$-th interval is the quadrilateral
$Q_t$, and a direct shoelace computation gives
$\operatorname{area}(Q_t)=2d_t$.

Second,

$$
M_K(\Pi)
\ge
\sum_jM_K(\Gamma_j')-2D+4r. \tag{2}
$$

To see this, start from the exact perimeter decomposition: $M_K(\Pi)$ is
$\sum_jM_K(\Gamma_j')$, minus the marked segments on $L_\pm$, plus the
crossing segments inside $L+K$.  For the $t$-th window, the marked
segments have lengths

$$
d_t+\beta_t-\alpha_t,\qquad d_t-\beta_t+\alpha_t
$$

with $d_t\ge|\beta_t-\alpha_t|$, because otherwise the two crossing edges
would cross in the strip, contradicting permissibility.  Hence their sum is
$2d_t$.  Each of the two crossing segments has $K$-length at least $2$,
because their endpoints lie on $L_+$ and $L_-$, whose $K$-distance is
$2$.  This gives (2), and equality in (2) is equivalent to

$$
\text{each crossing segment has $K$-length }2. \tag{2=}
$$

The window multigraph is connected: restoring the windows joins the pieces along the original connected traversal. Contracting each piece to one vertex gives a connected multigraph with $m$ vertices and $r$ edges, including point windows. Thus

$$
r\ge m-1. \tag{3}
$$

This argument permits repeated edges until equality is established.

Let $s$ be the area of $\square(K)$ after the normalization
$P_L=[-1,1]^2$.  Since $P_L$ is circumscribed, $s\le4$.  Combining
(1), (2), (R), and (3),

$$
\begin{aligned}
F(\Pi)
&\ge
\sum_j\left(
\frac{\operatorname{area}(\Gamma_j^*)}{s}
+\frac{M_K(\Gamma_j)}4
\right)
+\frac{2D}{s}+\frac{-2D+4r}{4}+1\\
&=
\sum_jF(\Gamma_j)
+D\left(\frac2s-\frac12\right)+(r-m+1).
\end{aligned}
\tag{4}
$$

The Bezdek–Lángi inequality applies to each totally separable subpacking, so $F(\Gamma_j)\ge |X_j|$. Since the labels cover $X$, $\sum_j |X_j|\ge n$.  In view of the assumed equality $F(\Pi)=n$, every
inequality in this chain is equality. In particular, the sets $X_j$ are pairwise disjoint.  Consequently:

1. $F(\Gamma_j)=|X_j|$ for all $j$.  By induction,
   $(X_j,\Gamma_j)\in\mathscr E(K)$.

2. Equality holds in (R):

   $$
   \operatorname{area}(\Gamma_j^*)=
   \operatorname{area}(\Gamma_j^{\prime *}),\qquad
   M_K(\Gamma_j)=M_K(\Gamma_j')
   $$

   for all $j$.  By the equality assertion of Lemma 2 for each clipped piece, subdividing if
   necessary, $\Gamma_j$ and $\Gamma_j'$ are the same listed curve.
   In particular, the marked segments needed for the reverse operation are
   side occurrences of $\Gamma_j$.

3. Equality holds in (2).  Hence each crossing segment has $K$-length
   $2$; equivalently the endpoint pairs satisfy the coherence conditions
   (A2) and (A2$^\prime$).

4. Both nonnegative excess terms in (4) vanish. Thus $r=m-1$, so the connected window multigraph is a tree, and either $D=0$, or $s=4$.  In the
   latter case $P_L$ has the same area as $\square(K)$, i.e. $L$ is a
   $\square(K)$-direction.  This is exactly condition (A3).

We now reverse the cutting.  Take the curves $\Gamma_1,\dots,\Gamma_m$,
mark on them the side occurrences just obtained from $\Gamma_j'$, and use
the corresponding windows.  Conditions (A1), (A2), (A2$^\prime$), and (A3)
have been verified; the
splicing reproduces $\Pi$, because $\Gamma_j'$ were obtained from
$\Pi$ by cutting along the same strip and because $\Gamma_j$ and
$\Gamma_j'$ are equal up to subdivision.  The center sets are disjoint and
their union is $X$, and the packing is the original totally separable
packing.  Therefore $(X,\Pi)$ is obtained from members of
$\mathscr E(K)$ by an admissible $L$-amalgamation, and hence belongs to
$\mathscr E(K)$.

This completes the induction and the proof of the theorem.

---

### 5. What the characterization says

The recursion separates two mechanisms.

* **Zero-area part.** If $D=0$, the operation is just joining two already
  extremal pieces by a doubled segment $[a,b]$ with $\|a-b\|=2$.  No
  condition on $L$ is needed.  Hence every totally separable contact tree with a permissible boundary traversal using each edge once in each direction is extremal; after subdivision this also covers
  representations such as $0\to2u\to4u\to0$ for three collinear touching
  centers.

* **Positive-area part.** If $D>0$, equality forces $L$ to be a
  $\square(K)$-direction.  The crossing edges of $\Pi$ must meet the
  strip in pairs of opposite $K$-radii.  Repeating the operation reconstructs
  the positive-area part as a tree of such $K$-strips.

For strictly convex $K$ the contact on each fixed support line is unique. In the window coordinates (A2′) this forces $\alpha_t=\beta_t$. The two crossing segments of that window are parallel translates. The classification is given by the recursive operation above.

If $K$ has flat sides, $\alpha$ and $\beta$ may differ inside the same
side face of $K$.  This is why further examples occur.  For example, if
$K=\square(K)=[-1,1]^2$, the triangle with vertices $0,(2,0),(2,2)$ is
extremal; here the line $x=1$ is a $\square(K)$-direction and both crossing
segments have $K$-length $2$, although one is not perpendicular to the
separating line.  Such examples are included above and were not covered by
the informal list in Remark 2 of the source.

---

### References

* K. Bezdek and Zs. Lángi, *Bounds for totally separable translative packings
  in the plane*, arXiv:1710.06886v1; published as Discrete Comput. Geom.
  **63** (2020), 49–72, DOI 10.1007/s00454-018-0029-6.  We use their
  Definition 2 and Remark 1 for permissible curves and their Theorem 1 for
  the inequality.  The hypotheses used there are exactly the hypotheses in
  the statement of the present problem: $K=-K$ is a planar convex body with
  interior, $\{x_i+K\}$ is totally separable, $\Pi$ is permissible with
  vertices in $X$, and $X\subseteq\Pi^*$.
* N. Oler, *An inequality in the geometry of numbers*, Acta Math. **105**
  (1961), 19–48.  Oler’s theorem is the non-separable analogue with a
  minimum circumscribed hexagon; it is not needed for the separable
  inequality, and its equality cases do not apply here.

Bezdek and Lángi also state the equality question as Problem 4 in *On separability in discrete geometry* (arXiv:2407.20169v2).

## Source

K. Bezdek and Z. Lángi, *Bounds for totally separable translative packings in the plane*, **arXiv:1710.06886v1**, §7, Problem 1, p. 16: “Characterize the case of equality in (2) of Theorem 1.” The inequality is Theorem 1, Equation (2), p. 3. Published in **Discrete & Computational Geometry 63(1) (2020), 49–72**.

The question is also stated as Problem 4, p. 13, in the authors' survey *On separability in discrete geometry*, **arXiv:2407.20169v2**.

[Problem 1 (PDF, p. 16)](https://arxiv.org/pdf/1710.06886v1#page=16) · [Theorem 1 (PDF, p. 3)](https://arxiv.org/pdf/1710.06886v1#page=3) · [Journal article](https://doi.org/10.1007/s00454-018-0029-6) · [Survey Problem 4 (PDF, p. 13)](https://arxiv.org/pdf/2407.20169v2#page=13)
