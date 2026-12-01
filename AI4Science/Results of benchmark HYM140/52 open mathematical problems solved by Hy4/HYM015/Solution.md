# HYM015 · Is the number of noncongruent equal-perimeter rectangular tiles bounded?

*HY4*

## Problem

Consider finite partitions of a rectangle into rectangular tiles with positive side lengths and pairwise disjoint interiors. Require all tiles to have the same perimeter and pairwise different areas; equivalently, for rectangles with a common perimeter, require the tiles to be pairwise noncongruent.

Is there an absolute upper bound on the number of tiles in such a partition, independent of the outer rectangle and the common perimeter? Or can such partitions have arbitrarily many tiles?

## Solution

### Answer

There is **no absolute upper bound**. In fact, for every $n\ge 4$ there is a rectangle tiled by exactly $2n-1$ rectangles, all with the same semiperimeter, and no two congruent. Since $2n-1\to\infty$, the number of tiles is unbounded.

A normalization is useful. By scaling the whole picture, assume the common semiperimeter is $1$. For a tile with sides $x$ and $1-x$, let

$$
\lambda=\min\{x,1-x\}\in(0,1/2].
$$

Then its area is $\lambda(1-\lambda)$, strictly increasing on $(0,1/2]$. Thus two such tiles have equal area iff they are congruent iff their $\lambda$'s are equal. So it suffices to make the $\lambda$'s pairwise distinct.

#### Literature note

The exact question appears in R. Nandakumar, *A Set of Questions in Combinatorial and Metric Geometry*, arXiv:1307.3472v5 (2015), §3, DOI [10.48550/arXiv.1307.3472](https://doi.org/10.48550/arXiv.1307.3472). Related but different literature includes the equal-area dual problem of C. Dalfó, M. A. Fiol, N. López, and A. Martínez-Pérez, *Discrete Math.* **344** (2021), 112389, DOI [10.1016/j.disc.2021.112389](https://doi.org/10.1016/j.disc.2021.112389), and the fixed-layout prescribed-perimeter theory of D. Eppstein, E. Mumford, B. Speckmann, and K. Verbeek, *SIAM J. Comput.* **41** (2012), 537–564, DOI [10.1137/110834032](https://doi.org/10.1137/110834032). These are not used as black boxes below; the proof is self-contained. Hence there are no external theorem hypotheses to check. The only algebraic facts used are elementary Fibonacci identities, proved inline.

---

### Construction

Let $F_0=0,F_1=1,F_2=1,\dots$ be the Fibonacci sequence. Fix an integer $n\ge4$, and put

$$
M=F_{2n}.
$$

For a real parameter $q$, define

$$
s_i=s_i(q)=\frac{2F_{2(n-i)}+q\bigl(F_{2i}+F_{2(n-i)}\bigr)}{M}\qquad(0\le i\le n).
$$

Then

$$
s_0=2+q,\qquad s_n=q,
$$

and the identity $F_{m+4}=3F_{m+2}-F_m$ gives

$$
s_{i+2}=3s_{i+1}-s_i\qquad(0\le i\le n-2). \tag{1}
$$

At $q=0$ write $s_i^0=s_i(0)=2F_{2(n-i)}/M$. We shall use the elementary inequalities

$$
2F_r<F_{r+2}<4F_r\quad(r\ge2),
$$

$$
4F_r<F_{r+4}\quad(r\ge1),\qquad
4F_r<F_{r+3}\quad(r\ge4).
$$

For instance, $F_{r+4}=5F_r+3F_{r-1}$ and $F_{r+3}=3F_r+2F_{r-1}$. Since $F_{2(n-i)}$ is strictly decreasing in $i$, these bounds imply

$$
\frac12<s_1^0<1,\qquad s_i^0\le s_2^0<\frac12\quad(i\ge2), \tag{2}
$$

and, for $1\le i\le n-1$,

$$
0<s_i^0-s_{i+1}^0
=\frac{2F_{2(n-i)-1}}M
\le \frac{2F_{2n-3}}M<\frac12. \tag{3}
$$

Here $\frac12<s_1^0<1$ uses $2F_r<F_{r+2}<4F_r$ with $r=2n-2$; $s_2^0<\frac12$ uses $4F_r<F_{r+4}$ with $r=2n-4$; and the last inequality uses $4F_r<F_{r+3}$ with $r=2n-3$.

Now set

$$
H=1-q,\qquad Y_i=1-s_i\quad(1\le i\le n),
$$

so $Y_n=H$, and set

$$
L=1+q-s_1,\qquad
X_j=L+1-s_{j+1}+s_{j+2}\quad(0\le j\le n-2).
$$

Using (1),

$$
X_0=s_1,\qquad X_j-X_{j-1}=s_{j+1}\quad(1\le j\le n-2). \tag{4}
$$

At $q=0$, the inequalities above give all the strict coordinate inequalities needed below:

$$
0<L<X_0<X_1<\cdots<X_{n-2},\qquad
0<Y_1<Y_2<\cdots<Y_n=H,
$$

and also

$$
s_1>\tfrac12,\quad s_{i+1}<\tfrac12,\quad
s_{j+1}-s_{j+2}<\tfrac12,\quad
L<\tfrac12,\quad s_1-q>\tfrac12.
$$

Since every $s_i(q)$ depends continuously on $q$, there is $\varepsilon_0>0$ such that these strict inequalities remain true for every $0<q<\varepsilon_0$.

For such a $q$, define the following $2n-1$ rectangles:

$$
A=[0,X_0]\times[0,Y_1],
$$

$$
B_i=[X_{i-1},X_i]\times[0,Y_{i+1}]
\qquad(1\le i\le n-2),
$$

$$
A^*=[0,L]\times[Y_1,H],
$$

$$
C_j=[L,X_j]\times[Y_{j+1},Y_{j+2}]
\qquad(0\le j\le n-2).
$$

These rectangles tile the outer rectangle

$$
R=[0,X_{n-2}]\times[0,H].
$$

To see this, put $Y_0=0$. On the strip $0<y<Y_1$, the rectangle $A$, followed by $B_1,\dots,B_{n-2}$, covers consecutive intervals from $0$ to $X_{n-2}$. For $1\le r\le n-1$, on the strip $Y_r<y<Y_{r+1}$, the rectangles

$$
A^*,\quad C_{r-1},\quad B_r,\quad B_{r+1},\dots,B_{n-2}
$$

(with the $B$'s omitted when $r=n-1$) cover the consecutive intervals

$$
[0,L],\ [L,X_{r-1}],\ [X_{r-1},X_r],\dots,[X_{n-3},X_{n-2}].
$$

Thus interiors are pairwise disjoint and the union is $R$.

The semiperimeters are all $1$. Indeed, by (4) and the definitions,

$$
A:\quad X_0+Y_1=s_1+(1-s_1)=1,
$$

$$
B_i:\quad (X_i-X_{i-1})+Y_{i+1}=s_{i+1}+(1-s_{i+1})=1,
$$

$$
A^*:\quad L+(H-Y_1)=(1+q-s_1)+(s_1-q)=1,
$$

$$
C_j:\quad (X_j-L)+(Y_{j+2}-Y_{j+1})
=(1-s_{j+1}+s_{j+2})+(s_{j+1}-s_{j+2})=1.
$$

It remains to prove noncongruence. After possibly shrinking $\varepsilon_0$, for every $0<q<\varepsilon_0$ the shorter-side parameter $\lambda$ is given by

$$
\lambda(A)=1-s_1,\qquad
\lambda(A^*)=1+q-s_1,
$$

$$
\lambda(B_i)=s_{i+1}\quad(1\le i\le n-2),\qquad
\lambda(C_j)=s_{j+1}-s_{j+2}\quad(0\le j\le n-2). \tag{5}
$$

At $q=0$, these values are

$$
\lambda_0(A)=\lambda_0(A^*)=1-s_1^0
=\frac{M-2F_{2n-2}}M=\frac{F_{2n-3}}M,
$$

$$
\lambda_0(B_i)=s_{i+1}^0=\frac{2F_{2(n-i-1)}}M
\quad(1\le i\le n-2),
$$

so the $B$-indices are $2,4,\dots,2n-4$, and

$$
\lambda_0(C_j)=s_{j+1}^0-s_{j+2}^0
=\frac{2F_{2n-2j-3}}M
\quad(0\le j\le n-2),
$$

so the $C$-indices are $1,3,\dots,2n-3$.

The only equality among the $B$- and $C$-values is $F_1=F_2$, namely

$$
\lambda_0(B_{n-2})=\lambda_0(C_{n-2}).
$$

The $A,A^*$ value $F_{2n-3}/M$ is not equal to any $2F_m/M$: if $m=1$ or $m=2$, then $2F_m=F_3$, while $2n-3\ge5$; if $m\ge3$, then

$$
F_{m+1}<2F_m<F_{m+2},
$$

so $2F_m$ is not a Fibonacci number. Hence at $q=0$ the only repetitions in the multiset of $\lambda$-values are

$$
\{A,A^*\},\qquad \{B_{n-2},C_{n-2}\}. \tag{6}
$$

Let $\delta>0$ be the minimum distance between two distinct values occurring at $q=0$. Shrink $\varepsilon_0$ to some $0<\varepsilon<\varepsilon_0$ so that, for every tile $T$,

$$
|\lambda_q(T)-\lambda_0(T)|<\delta/3
\quad\text{whenever }0<q<\varepsilon.
$$

If two tiles have distinct $\lambda_0$-values, their $\lambda_q$-values remain distinct. If they have the same $\lambda_0$-value, then by (6) they are either $A,A^*$ or $B_{n-2},C_{n-2}$. But (5) gives

$$
\lambda_q(A^*)-\lambda_q(A)=q>0,
$$

and

$$
\lambda_q(B_{n-2})-\lambda_q(C_{n-2})
=s_{n-1}-(s_{n-1}-q)=q>0.
$$

Thus all $\lambda_q$'s are pairwise distinct for every $0<q<\varepsilon$.

Therefore, for each $n\ge4$, any sufficiently small positive $q$ gives a valid tiling with $2n-1$ equal-perimeter rectangles and pairwise different areas. One may choose $q$ rational and clear denominators if an integer-sided example is desired.

Since $2n-1$ is arbitrarily large, **no absolute upper bound exists**.

## Source

R. Nandakumar, *A Set of Questions in Combinatorial and Metric Geometry*, **arXiv:1307.3472v5**, §3, p. 5, the paragraph beginning “Conjectures,” specifically the conjecture excluding layouts “with the number of isoperimetric tiles arbitrarily large.”

Related explicit formulation: R. Nandakumar, *Which rectangles can be cut into finitely many rectangles all with same perimeter and different areas?*, **MathOverflow, 12 August 2023**, final paragraph.

[Original conjecture (PDF, p. 5)](https://arxiv.org/pdf/1307.3472v5#page=5) · [MathOverflow follow-up](https://mathoverflow.net/questions/452591/which-rectangles-can-be-cut-into-finitely-many-rectangles-all-with-same-perimete)
