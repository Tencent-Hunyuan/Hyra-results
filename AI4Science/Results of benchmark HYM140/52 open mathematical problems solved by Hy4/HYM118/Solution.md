# HYM118 · Improved utility for efficient private vector release with logarithmic randomness

*HY4*

## Problem

For every integer $d\geq2$ and rational $0<\varepsilon\leq1$, construct a uniform randomized algorithm $A_{d,\varepsilon}$ taking a rational vector $v\in\mathbb Q^d$ and returning a rational vector $Y$. Require pure metric differential privacy: for all $v,v'\in\mathbb Q^d$ with $\|v-v'\|_\infty\leq1$ and every set $E\subseteq\mathbb Q^d$,

$$
\Pr[A_{d,\varepsilon}(v)\in E]\leq e^\varepsilon\Pr[A_{d,\varepsilon}(v')\in E].
$$

For an absolute constant $C$, uniformly over $d,\varepsilon,v$, require

$$
\mathbb E\|Y-v\|_\infty\leq C\frac{d\sqrt{\log(2d)}}{\varepsilon},\qquad \mathbb E[\text{number of independent unbiased random bits used}]\leq C\log(2d).
$$

The algorithm must halt almost surely and have expected bit-operation running time polynomial in $d$, the binary encoding lengths of $v$ and $\varepsilon$, and $1/\varepsilon$. It receives no free public randomness or ideal continuous random sample. This gives a pure $\varepsilon$-DP mechanism for every rational-valued statistic whose change on neighboring datasets has $\ell_\infty$ norm at most one, by first evaluating the statistic and then applying $A_{d,\varepsilon}$. The target is the stated square-root logarithmic loss; it does not require optimal $O(d/\varepsilon)$ error.

## Solution

We solve the stated problem.  The construction is a modification of the exponential partition mechanism of Ghentiyala–Kamath–Kumar–Manurangsi (GKMP, arXiv:2609.02880).  The new ingredient is a different explicit rounding rule: instead of GKMP's linear score $\sum_i\{x_i-a/d\}$, we use the *squared circular distance*

$$
\Phi_a(x)=\sum_i \operatorname{cyc}(x_i-a/d)^2,\qquad \operatorname{cyc}(t)=\min_{m\in\mathbb Z}|t-m|.
$$

This keeps all cell-distance computations linear-programming computable (crucial for exact rational output) while improving the multi-scale locality bound from $(\ell+1)^{O(d/\ell)}$ to $d^{O(1)}e^{O(d/\ell)}$.

We also use two standard tools:
* exact rational linear programming (Khachiyan/ellipsoid or any weakly polynomial LP algorithm with rational rounding) as a polynomial-bit subroutine; and
* the Fast Loaded Dice Roller of Saad–Freer–Rinard–Mansinghka (FLDR), which samples an explicitly listed finite rational distribution with expected unbiased bits $H+O(1)$ and expected preprocessing/sampling time polynomial in the list size and the bit length of the weights.

### 1. Parameters

Let

$$
\Lambda=\lceil \log_2(2d)\rceil,\qquad B=\lceil \sqrt{\Lambda}\rceil .
$$

Then $\Lambda=\Theta(\log(2d))$ and $B=\Theta(\sqrt{\log(2d)})$, with absolute constants.  These integers are computable from $d$ in time $\operatorname{poly}(d)$.

Let

$$
q=\frac{2}{2+\varepsilon}.
$$

For $0<\varepsilon\le1$, put $\nu=\varepsilon/2\in(0,1/2]$.  Since $\nu/2\le\log(1+\nu)\le\nu$,

$$
e^{-\varepsilon/2}\le q=e^{-\log(1+\nu)}\le e^{-\varepsilon/4}. \tag{1}
$$

Write $\eta=-\log q\in[\varepsilon/4,\varepsilon/2]$.

For definiteness, the proof below verifies Lemma 1 with $C_1=64$, the enumeration bound (12) with $\Gamma=100$, and the sampler bounds with $B_0=1000$.  With those choices one may take $K_0=10000$.  These constants are deliberately wasteful and are not optimized; keeping their names makes the proof readable.  Set

$$
\rho=\frac{K_0 d B}{\varepsilon},\qquad \tau=\left\lceil\frac{K_0\Lambda}{\varepsilon}\right\rceil . \tag{2}
$$

Both are rational because $\varepsilon\in\mathbb Q$.  The final utility will be $O(\rho)=O(d\sqrt{\log(2d)}/\varepsilon)$.  The sampler annulus width $\tau$ is allowed to be $O(\log d/\varepsilon)$; it is only an implementation parameter and does not increase the output error.

### 2. The rounding map

For $t\in\mathbb R$, let $\operatorname{cyc}(t)=\min_{m\in\mathbb Z}|t-m|\in[0,1/2]$.  For rational $t$ this is rational and computable by one floor operation.

For $x=(x_1,\dots,x_d)\in\mathbb R^d$, define

$$
\alpha(x)=\arg\min_{a\in\{0,\dots,d-1\}}\Phi_a(x),\qquad
\Phi_a(x)=\sum_{i=1}^d \operatorname{cyc}(x_i-a/d)^2,
$$

breaking ties by the smallest $a$.  Define the centered rounding

$$
R_0(x)_i=\frac{\alpha(x)}d+\left\lfloor x_i-\frac{\alpha(x)}d+\frac12\right\rfloor .
$$

Then $\|R_0(x)-x\|_\infty\le 1/2$.  To have unit-radius cells, set

$$
R(x)=2R_0(x/2).
$$

Then $\|R(x)-x\|_\infty\le1$.  Finally scale by $\rho$:

$$
R_\rho(x)=\rho\,R(x/\rho).
$$

Let $\mathcal P_\rho$ be the partition into nonempty fibers of $R_\rho$.  Every cell has a unique rational representative $r(P)\in P$, namely its image under $R_\rho$, and

$$
\|z-r(P)\|_\infty\le \rho\qquad(z\in P). \tag{3}
$$

An output of $R_\rho$ has the form

$$
r_{a,z}=2\rho\left(\frac ad+z\right),\qquad a\in\{0,\dots,d-1\},\ z\in\mathbb Z^d. \tag{4}
$$

The pair $(a,z)$ is unique: if $a/d+z=a'/d+z'$, then $a-a'=d(z'-z)$, so $a=a'$ because $0\le a,a'<d$.  Conversely every such vector is fixed by $R_\rho$: at the point $a/d+z$, the value $\Phi_a$ is $0$ and every $\Phi_b$, $b\ne a$, is positive.  Thus $\mathcal P_\rho$ is indexed exactly by the pairs $(a,z)$.

For $x\in\mathbb R^d$, $\Delta_P(x)=\inf_{y\in P}\|x-y\|_\infty$.  Write $A_{d,\varepsilon}(v)$, abbreviated $\mathcal M(v)$, for the randomized mechanism that samples a cell $P$ with probability proportional to

$$
w_P(v)=q^{\lceil \Delta_P(v)\rceil}. \tag{5}
$$

and outputs $r(P)$.  Section 8 gives an exact finite-bit sampler for this distribution.

### 3. Locality lemma

We first prove the locality bound for $R_0$.  For $b\in\{0,\dots,d-1\}$ and $x\in\mathbb R^d$, call

$$
S_b(x,r)=\left\{i:\operatorname{dist}_{\mathbb R/\mathbb Z}\left(x_i,\frac bd+\frac12\right)\le r\right\}
$$

the set of coordinates within circular distance $r$ of a rounding boundary for shift $b$.

#### Lemma 1 (boundary sparsity at points where a shift occurs)

There is an absolute constant $C_1$ (one may take $C_1=64$) such that the following holds.  If $0<r\le1/2$, $x\in\mathbb R^d$, and for some $z\in B_\infty(x,r)$ we have $\alpha(z)=b$, then

$$
|S_b(x,r)|\le C_1(1+dr). \tag{6}
$$

**Proof.**  If $d<4$ or $r\ge 1/32$, then $d\le64(1+dr)$ and (6) is trivial.  Hence assume $d\ge4$ and $r<1/32$.

Let $h=m/d$, where $m=\lceil 8dr\rceil$.  Since $8dr<d/4$, we have $0<h\le1/2$.  Since $\alpha(z)=b$,

$$
\Phi_{b+m}(z)\ge\Phi_b(z),\qquad \Phi_{b-m}(z)\ge\Phi_b(z),
$$

indices modulo $d$.  For a coordinate write $u=z_i-b/d$ modulo $1$, represented in $[-1/2,1/2]$, and let

$$
t_i=\operatorname{dist}_{\mathbb R/\mathbb Z}(z_i-b/d,1/2)=1/2-|u|.
$$

A direct one-dimensional calculation gives

$$
\operatorname{cyc}(u-h)^2+\operatorname{cyc}(u+h)^2-2\operatorname{cyc}(u)^2
=
2h^2-2(h-t_i)_+ . \tag{7}
$$

Indeed, if $t_i\ge h$ then $u\pm h$ do not cross the boundary and the identity gives $2h^2$.  If $t_i<h$, write $u=\pm(1/2-t_i)$ and compute the two sides; they are equal.

Summing (7) over coordinates and using the two selected inequalities,

$$
0\le \Phi_{b+m}(z)+\Phi_{b-m}(z)-2\Phi_b(z)
=2dh^2-2\sum_i(h-t_i)_+ . \tag{8}
$$

If $i\in S_b(x,r)$, then $\|z-x\|_\infty\le r$ implies $t_i\le2r$.  Also $h\ge8r$, so $h-2r>0$, and therefore

$$
|S_b(x,r)|(h-2r)\le \sum_i(h-t_i)_+\le dh^2. \tag{9}
$$

Let $s=dr$.  If $s<1/8$, then $m=1$, $h=1/d$, and (9) gives $|S_b|\le1/(1-2s)<4/3$.  If $s\ge1/8$, then $h\le(8s+1)/d\le16s/d$ and $h-2r\ge6s/d$, so (9) gives $|S_b|\le256s/6$.  Thus in all cases $|S_b|\le64(1+dr)$. $\square$

#### Lemma 2 (multi-scale locality)

For every $x\in\mathbb R^d$ and $0<r\le1/2$,

$$
|R_0(B_\infty(x,r))|\le \exp(100(\ln(2d)+dr)). \tag{10}
$$

Consequently, for every $T>0$,

$$
|\{R_\rho\text{-cells meeting }B_\infty(x,T)\}|
\le \exp\!\left(100\left(\ln(2d)+\frac{dT}{\rho}\right)\right). \tag{11}
$$

**Proof.**  Fix $r\le1/2$.  For each shift $b$ that occurs at some $z\in B_\infty(x,r)$, Lemma 1 gives $|S_b(x,r)|\le64(1+dr)$.  For fixed $b$, all coordinates outside $S_b$ have a unique possible rounded integer; each coordinate inside $S_b$ has at most three possible rounded integers (including the two boundary closures).  Hence the number of outputs with this $b$ is at most $3^{64(1+dr)}$.  Multiplying by at most $d$ shifts,

$$
\log |R_0(B_\infty(x,r))|
\le \ln d+64(1+dr)\ln3
\le 100(\ln(2d)+dr),
$$

where the last inequality uses $d\ge2$.

For the scaled map, write $t=T/\rho$.  If $t<1/16$, apply the displayed bound for $R_0(x/2)$ with radius $t/2$; this gives (11) immediately.  If $t\ge1/16$, use crude coordinate enumeration: for each shift each coordinate has at most $t+3$ choices.  Since $t\ge1/16$, one has $t+3\le49t$, and hence $\ln(t+3)\le64t$ (for $t\le1$, $\ln(t+3)\le\ln49<64t$; for $t\ge1$, $\ln(t+3)\le\ln49+\ln t\le4+t\le64t$).  Thus

$$
\log\bigl(d(t+3)^d\bigr)\le\ln d+64dt\le100(\ln(2d)+dt).
$$

This proves (11). $\square$

We shall use (11) in the form

$$
N_\rho(T):=\sup_x|\{P:\Delta_P(x)\le T\}|
\le \exp\!\left(\Gamma\left(\ln(2d)+\frac{dT}{\rho}\right)\right),\qquad \Gamma:=100. \tag{12}
$$

Indeed, if $\Delta_P(x)\le T$, then for every $\delta>0$ the cell $P$ contains an actual point in $B_\infty(x,T+\delta)$, hence is counted by the left side of (11) with $T+\delta$.  Letting $\delta\downarrow0$ gives (12).

With $K_0=10000$,

$$
\frac{\Gamma d}{\rho}=\frac{100\varepsilon}{K_0B}\le\frac{\varepsilon}{8}\le\frac{\eta}{2}. \tag{13}
$$

Therefore the normalizing constant is finite: if $D_P=\lceil\Delta_P(v)\rceil$, then $\#\{P:D_P=k\}\le N_\rho(k)$, so

$$
Z(v):=\sum_P q^{D_P}
\le \sum_{k\ge0}N_\rho(k)q^k
\le e^{\Gamma\ln(2d)}\sum_{k\ge0}e^{-(\eta-\Gamma d/\rho)k}
<\infty.
$$

Also $Z(v)\ge1$, because the cell containing $v$ has $\Delta=0$.  Hence the weights in (5) are well-defined.

### 4. Cell distances are linear programs

Fix a cell $P=P_{a,z}$ with representative as in (4).  Put

$$
u=\frac{x}{2\rho},\qquad
\theta_i=u_i-\frac ad-z_i .
$$

Points of $P_{a,z}$ are exactly

$$
x=2\rho\left(\frac ad+z+q\right),
$$

where $q_i\in[-1/2,1/2)$ and $\alpha(a/d+q)=a$.  The set of allowed $q$'s depends on $a$ but not on $z$.

For $\delta\in[0,1]$ define

$$
f_\delta(s)=s^2-\operatorname{cyc}(s+\delta)^2,\qquad -1/2\le s\le1/2.
$$

Explicitly,

$$
f_\delta(s)=\max\Big\{
-2\delta s-\delta^2,\quad
2(1-\delta)s-(1-\delta)^2
\Big\}. \tag{14}
$$

Indeed this is checked by splitting according to whether $s+\delta\le1/2$ or $s+\delta>1/2$.  Thus $f_\delta$ is a maximum of two affine functions.

The closure of $P_{a,z}$ is described by

$$
-\frac12\le q_i\le\frac12
$$

and, for every $b\ne a$,

$$
\sum_i f_{\delta_{ab}}(q_i)\le0,\qquad \delta_{ab}=(a-b\bmod d)/d.
$$

Because $f_\delta$ is the maximum of the two affine functions in (14), each such inequality is linearized by auxiliary variables $\zeta_{i,b}$:

$$
\zeta_{i,b}\ge -2\delta_{ab}q_i-\delta_{ab}^2,\qquad
\zeta_{i,b}\ge 2(1-\delta_{ab})q_i-(1-\delta_{ab})^2,\qquad
\sum_i \zeta_{i,b}\le0. \tag{15}
$$

The actual cell differs from its closure by the half-open coordinate conditions $q_i<1/2$ and by strict inequalities for tied shifts with smaller index.  The closure set is convex.  Moreover $q=0$ is strictly feasible for all non-$a$ shift inequalities and for the coordinate inequalities.  For any closure point $q$ and $0\le t<1$, convexity of each $f_{\delta_{ab}}$ gives

$$
\sum_i f_{\delta_{ab}}(tq_i)
\le (1-t)\sum_i f_{\delta_{ab}}(0)+t\sum_i f_{\delta_{ab}}(q_i)
<0,
$$

because $\sum_i f_{\delta_{ab}}(0)=-d\,\operatorname{cyc}(\delta_{ab})^2<0$ when $b\ne a$.  Also $tq_i\in(-1/2,1/2)$.  Thus $tq$ lies in the actual cell, so the actual cell is dense in its closure and the infimum distances agree.

Therefore, for the query point $x$,

$$
\Delta_{P_{a,z}}(x)
=2\rho\min_{q\text{ satisfying (15)}}
\max_i|\theta_i-q_i|,
$$

which is a linear program in $O(d^2)$ variables and constraints with rational coefficients.  Exact rational LP computes $\Delta_{P_{a,z}}(v)$ exactly in bit time polynomial in $d$, the encoding lengths of $v,\varepsilon$ and the cell index $(a,z)$, and $1/\varepsilon$. Section 8 bounds the index lengths on each sampled shell.  In particular $\lceil\Delta_P(v)\rceil$ is computable exactly in polynomial time.

### 5. Enumerating nearby cells in polynomial time

We need to enumerate all cells with $\Delta_P(v)\le T$ in time polynomial in $d$, $N_\rho(T)$, and the input bit length.

Write $u=v/(2\rho)$, $r=T/(2\rho)$.  If $r\ge1/32$, use crude coordinate enumeration: for each $a$, each coordinate has at most $T/\rho+3$ possible $z_i$'s.  The number of candidates is bounded by (11).

If $r<1/32$, do the following for each $a$.  Compute

$$
S_a=\left\{i:\operatorname{dist}_{\mathbb R/\mathbb Z}\left(u_i,\frac ad+\frac12\right)\le r\right\}.
$$

If $|S_a|>C_1(1+dr)$, skip this $a$.  This is safe: if some cell with shift $a$ had $\Delta_P(v)\le T$, then for every sufficiently small $\delta>0$ there would be an actual point of that cell in $B_\infty(v,T+2\rho\delta)$ selecting $a$.  Applying Lemma 1 to the center $u=v/(2\rho)$ with radius $r+\delta$ and letting $\delta\downarrow0$ gives $|S_a|\le C_1(1+dr)$, contradiction.

If $|S_a|\le C_1(1+dr)$, then outside $S_a$ the limiting integer $z_i$ is forced; inside $S_a$ there are at most three possible limiting integers.  Thus we enumerate at most $3^{|S_a|}$ candidates for this $a$.  For each candidate we solve the LP of Section 4 and keep those with $\Delta\le T$.  The total work is bounded by $\operatorname{poly}(\log(2d),dT/\rho,N_\rho(T),\text{input bit length})$.

### 6. Privacy

For neighboring $v,v'$ with $\|v-v'\|_\infty\le1$, each $\Delta_P$ is 1-Lipschitz, hence

$$
\left|\lceil\Delta_P(v)\rceil-\lceil\Delta_P(v')\rceil\right|\le1.
$$

Therefore unnormalized weights in (5) differ by at most $q^{-1}$.  Normalizing constants also differ by at most $q^{-1}$.  Thus, for each cell $P$, and using $e^{2\eta}\le e^\varepsilon$ from (1),

$$
\Pr[\mathcal M(v)=r(P)]\le q^{-2}\Pr[\mathcal M(v')=r(P)]
\le e^{2\eta}\Pr[\mathcal M(v')=r(P)]\le e^\varepsilon\Pr[\mathcal M(v')=r(P)].
$$

Summing over any measurable $E\subseteq\mathbb Q^d$ proves pure $\varepsilon$-DP.  The support is $\mathcal P_\rho$, independent of $v$.

### 7. Utility

Let $D_P=\lceil\Delta_P(v)\rceil$ and $L=\ln(2d)$.  Let

$$
F_j=\bigl|\{P:D_P\le j\}\bigr|.
$$

Then $F_j\le N_\rho(j)$.  We first bound the upper tail of $D$.  By summation by parts, for every integer $j\ge0$,

$$
\frac1{Z(v)}\sum_{P:D_P>j}q^{D_P}
=
\frac1{Z(v)}\sum_{k>j}(F_k-F_{k-1})q^k
\le
\frac1{Z(v)}(1-q)\sum_{k>j}F_kq^k.
$$

Using $Z(v)\ge1$, (12), and (13),

$$
\Pr[D_P>j]
\le
(1-q)e^{\Gamma L}\sum_{k>j}e^{-(\eta-\Gamma d/\rho)k}
\le
(1-q)e^{\Gamma L}\sum_{k>j}e^{-\eta k/2}.
$$

Since $q=e^{-\eta}$,

$$
(1-q)\sum_{k>j}e^{-\eta k/2}
=
\frac{1-e^{-\eta}}{1-e^{-\eta/2}}e^{-\eta(j+1)/2}
=
(1+e^{-\eta/2})e^{-\eta(j+1)/2}
\le
2e^{-\eta(j+1)/2}.
$$

Thus

$$
\Pr[D_P>j]\le 2e^{\Gamma L-\eta(j+1)/2}. \tag{16}
$$

Let $J=\lceil4\Gamma L/\eta\rceil$.  Since $D_P$ is a nonnegative integer and $\Delta_P\le D_P$,

$$
\mathbb E[\Delta_P]
\le \mathbb E[D_P]
=\sum_{j\ge0}\Pr[D_P>j]
\le J+\sum_{j\ge J}\Pr[D_P>j].
$$

By (16),

$$
\sum_{j\ge J}\Pr[D_P>j]
\le
\frac{2e^{\Gamma L-\eta(J+1)/2}}{1-e^{-\eta/2}}
\le
\frac{8e^{\Gamma L-\eta J/2}}{\eta}
\le
\frac{8e^{-\Gamma L}}{\eta},
$$

where $1-e^{-\eta/2}\ge\eta/4$ because $\eta\le\varepsilon/2\le1/2$, and $\eta J/2\ge2\Gamma L$.  Now $\eta\ge\varepsilon/4$, so

$$
\frac{8e^{-\Gamma L}}{\eta}
\le
\frac{32e^{-\Gamma L}}{\varepsilon}
\le
\rho,
$$

because $\rho=K_0dB/\varepsilon$, $d\ge2$, and $K_0=10000$.  Also

$$
J\le \frac{4\Gamma L}{\eta}+1
\le \frac{16\Gamma L}{\varepsilon}+1
\le \rho,
$$

using $L=\ln(2d)\le dB$ (direct for $d=2$, and $L\le d$ for $d\ge3$), $K_0\ge32\Gamma$, and $\rho\ge2$.  Hence $\mathbb E[\Delta_P]\le2\rho$.  If $Y=r(P)$, (3) gives

$$
\mathbb E\|Y-v\|_\infty
\le \rho+\mathbb E[\Delta_P]
\le 3\rho
=
O\!\left(\frac{d\sqrt{\log(2d)}}{\varepsilon}\right).
$$

### 8. Exact sampler

We use GKMP's rejection sampler (Algorithm 3 in their paper), adapted with our improved $N_\rho(T)$.  Let $D_P=\lceil\Delta_P(v)\rceil$ and $w_P=q^{D_P}$.

Take $B_0=1000$ and $K_0=10000$.  We verify the required shell bounds.  For $T=(m+1)\tau$,

$$
\frac{dT}{\rho}
=\frac{(m+1)\varepsilon\tau}{K_0B}
\le (m+1)\left(\frac{\Lambda}{B}+\frac{\varepsilon}{K_0B}\right)
\le 2(m+1)\Lambda,
$$

because $\Lambda\ge2$, $B\ge1$, $K_0\ge1$, and $\varepsilon\le1$.  Also $\ln(2d)\le\Lambda\ln2$.  Hence, using (12),

$$
N_\rho(T)
\le \exp\!\left(100\bigl(\Lambda\ln2+2(m+1)\Lambda\bigr)\right).
$$

For $d\ge2$, $\ln d\ge\Lambda/4$: this is checked directly for $d=2,3$, while for $d\ge4$,
$\Lambda\le2+\log_2 d\le4\ln d$.  Therefore

$$
N_\rho(T)
\le \exp\!\left(400\ln d\bigl(\ln2+2m+2\bigr)\right)
\le d^{1000(m+2)}.
$$

Thus $N_m:=d^{B_0(m+2)}$ upper-bounds $|\{P:\Delta_P(v)\le(m+1)\tau\}|$.

Next,

$$
q^\tau\le e^{-\eta\tau}
\le e^{-(\varepsilon/4)(K_0\Lambda/\varepsilon)}
=e^{-2500\Lambda},
$$

whereas $d^{3B_0}=d^{3000}\le e^{3000\Lambda\ln2}$.  Since $2500-3000\ln2>400$,

$$
q^\tau d^{3B_0}\le e^{-400\Lambda}<\frac12. \tag{17}
$$

This is the sampler condition; $K_0=10000$ also implies the normalization/tail condition (13).

Define the disjoint shells

$$
L_0=\{P:D_P\le\tau\},\qquad
L_m=\{P:m\tau<D_P\le(m+1)\tau\}\quad(m\ge1).
$$

They partition all cells.  Enumerate $L_0$ exactly using Section 5, and compute

$$
W_0=\sum_{P\in L_0}w_P.
$$

The cell containing $v$ has $D_P=0$, so $W_0\ge1$.

For $m\ge1$, set

$$
U_m=N_m q^{m\tau}=d^{B_0(m+2)}q^{m\tau},\qquad
\gamma=\frac{U_{m+1}}{U_m}=d^{B_0}q^\tau.
$$

By (17), $U_1=d^{3B_0}q^\tau\le1/2$ and $\gamma=d^{B_0}q^\tau\le1/(2d^{2B_0})\le1/2$.  Hence

$$
S:=\sum_{m\ge1}U_m=\frac{U_1}{1-\gamma}\le2U_1\le1.
$$

Let $U=W_0+S$.  Since $W_0\ge1$, every proposed round is accepted with probability at least $1/2$ after the usual conditioning (proof below).

#### Sampler
Repeat independently until a return occurs:

1. Sample $b_0\sim\mathrm{Ber}(W_0/U)$ exactly using FLDR.
2. If $b_0=1$, sample $P\in L_0$ with probability $w_P/W_0$ using FLDR on the explicit finite list $L_0$, and return $r(P)$.
3. Otherwise sample $M\in\{1,2,\dots\}$ from $\mathrm{Geom}(1-\gamma)$: $\Pr[M=m]=(1-\gamma)\gamma^{m-1}$.  Sample this by repeated exact Bernoulli$(1-\gamma)$ using FLDR.
4. Enumerate $L_M=\{P_1,\dots,P_h\}$ exactly using Section 5.  By construction $h\le N_M$.
5. Sample $J$ uniformly from $\{1,\dots,N_M\}$ by the standard rejection method from unbiased bits.
6. If $J>h$, restart.  If $J\le h$, let $P=P_J$ and sample

$$
b_1\sim\mathrm{Ber}\!\left(q^{D_P-M\tau}\right)
$$

exactly using FLDR; if $b_1=1$, return $r(P)$; otherwise restart.

For $P\in L_0$, one round proposes it with probability $W_0/U\cdot w_P/W_0=w_P/U$.  For $P\in L_m$, $m\ge1$, one round proposes it with probability

$$
\frac{S}{U}\cdot(1-\gamma)\gamma^{m-1}\cdot\frac1{N_m}\cdot q^{D_P-m\tau}
=\frac{U_m}{U}\cdot\frac1{N_m}\cdot q^{D_P-m\tau}
=\frac{q^{D_P}}{U}=\frac{w_P}{U}.
$$

Thus, conditional on acceptance, $P$ has probability proportional to $w_P$.  The total acceptance probability in one round is

$$
\frac{W_0+\sum_{m\ge1}\sum_{P\in L_m}w_P}{U}
=\frac{Z}{U}.
$$

Since $Z\ge W_0\ge1$ and $U=W_0+S\le W_0+1\le2Z$, the acceptance probability is at least $1/2$.  Hence the sampler halts almost surely.

#### Expected running time
The enumeration of $L_0$ costs $\operatorname{poly}(N_0)=\operatorname{poly}(d)$ LP calls.  In one proposed round, if the geometric index is $M=m$, enumeration costs at most $N_m=d^{B_0(m+2)}$.  Since

$$
\gamma d^{B_0}=d^{2B_0}q^\tau\le\frac{1}{2d^{B_0}}\le\frac12,
$$

we have

$$
\mathbb E[N_M]
=(1-\gamma)d^{3B_0}\sum_{m\ge1}(\gamma d^{B_0})^{m-1}
\le2d^{3B_0}
=\operatorname{poly}(d).
$$

For $M=m$, all candidates have $D_P\le(m+1)\tau$, so all candidate coordinates and rational weights have bit length polynomial in $d$, the bit lengths of $v$ and $\varepsilon$, $1/\varepsilon$, $\tau$, and $m$.  Since $\tau=O(\log d/\varepsilon)$, and since the same geometric-series estimate also bounds

$$
\mathbb E\!\left[N_M\operatorname{poly}(M)\right]
$$

by $\operatorname{poly}(d,1/\varepsilon,\text{input bit lengths})$, the expected bit work per proposed round is polynomial.  The number of rounds is geometric with constant success probability, so the total expected bit-operation time is polynomial as required.

#### Expected random bits
In one proposed round:
* $b_0$, the geometric sampler, and $b_1$ are Bernoulli distributions with rational parameters; FLDR samples each with $O(1)$ expected bits.
* The uniform choice of $J\in[N_M]$ costs $O(\log N_M)=O(B_0(M+2)\log d)$.  Since $\mathbb E[M]=O(1)$, this is $O(\log d)$ in expectation.
* Sampling from $L_0$ costs at most $\log|L_0|+O(1)=O(\log d)$ bits using FLDR, because $|L_0|\le N_0=d^{2B_0}$.

Thus one proposed round has expected bit cost $O(\log d)$.  The acceptance probability is at least $1/2$, and proposals are iid, so the expected bit cost until acceptance is at most twice that: $O(\log d)$.

### 9. Conclusion

For every $d\ge2$ and rational $0<\varepsilon\le1$, the algorithm above:
* is uniform and explicitly computable from $d,\varepsilon,v$;
* uses no public randomness and no continuous sample;
* outputs rational vectors;
* halts almost surely;
* is pure $\varepsilon$-DP for $\ell_\infty$-adjacency radius $1$;
* composes with any rational statistic $f$ of $\ell_\infty$-sensitivity at most $1$ by running the mechanism on $f(x)$;
* has expected $\ell_\infty$ error $O(d\sqrt{\log(2d)}/\varepsilon)$;
* uses $O(\log(2d))$ expected unbiased random bits; and
* has expected bit-operation time polynomial in $d$, the encodings of $v,\varepsilon$, and $1/\varepsilon$.

This proves the theorem.

## Source

Surendra Ghentiyala, Pritish Kamath, Ravi Kumar, and Pasin Manurangsi, *Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries*, public STOC 2027 submission #514 (2026), Theorem 1.1 and Section 4; Theorem 5.1, PDF p. 18; Lemma 5.9, PDF pp. 23-24; Section 6, PDF p. 24; arXiv:2609.02880.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf) | [arXiv:2609.02880](https://arxiv.org/abs/2609.02880)
