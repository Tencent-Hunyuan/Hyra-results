# HYM065 · A tight small-query quantum attack on the XOR of two random permutations

*HY4*

## Problem

Let $n\ge 1$, let $N=2^n$, and let $P_1,P_2$ be independently and uniformly sampled permutations of $\{0,1\}^n$. Define

$$
F(x)=P_1(x)\oplus P_2(x).
$$

Compare two experiments. In the first, a quantum algorithm receives the oracle $O_F$. In the second, it receives $O_R$, where $R$ is a uniformly random function from $\{0,1\}^n$ to itself. For a function $f$, its oracle acts as

$$
O_f|x,y\rangle=|x,y\oplus f(x)\rangle.
$$

The algorithm receives access only to the challenge function. It may use auxiliary registers, intermediate measurements, and adaptive quantum queries, and finally outputs a bit. Its distinguishing advantage is

$$
\operatorname{Adv}_{n}(A)=
\left|
\Pr_{P_1,P_2,A}[A^{O_F}=1]
-\Pr_{R,A}[A^{O_R}=1]
\right|,
$$

where the probabilities include the sampled functions and the algorithm's randomness and measurements. The algorithm and its initial state are independent of the sampled functions.

Do there exist absolute constants $c_0,c_1>0$ and $n_0$, and an explicitly specified uniform family of quantum query algorithms $A_{n,q}$, such that for every $n\ge n_0$ and every integer

$$
2\le q\le \left\lfloor c_0N^{1/3}\right\rfloor,
$$

$A_{n,q}$ uses at most $q$ challenge-oracle calls and satisfies

$$
\operatorname{Adv}_{n}(A_{n,q})\ge c_1\frac{q^3}{N^2}?
$$

Only oracle calls are charged in this query model.

## Solution

We answer the question in the affirmative.

The only external quantum-search input used below is the exact success probability of Grover search: if a Grover search is run for $T$ iterations from the uniform state on a universe of size $U$ and $m$ items are marked, then the final measurement is marked with probability

$$
\sin ^2\!\bigl((2T+1)\theta\bigr),\qquad \sin ^2\theta=\frac mU .
$$

This is the Boyer--Brassard--Høyer--Tapp formula, *Tight Bounds on Quantum Searching*, Fortschritte der Physik 46 (1998), 493--506, arXiv:quant-ph/9605034; the collision algorithm of Brassard--Høyer--Tapp, LATIN 1998, arXiv:quant-ph/9705002, uses the same amplification. Here the hypotheses are satisfied verbatim: after the initial measured list queries, the marked set is fixed and independent of the Grover state.

We implement each phase flip by computing $f(x)$, comparing it with the stored list, and then uncomputing $f(x)$; this costs two challenge-oracle calls per Grover iteration. We also use one final challenge query to verify the measured input. Only these calls are charged.

---

### 1. The algorithms

Let $G=\{0,1\}^n$, $|G|=N=2^n$. All $x_i$'s below are distinct and explicit; for instance, take the binary encodings of $0,\dots,L-1$.

Constants $c_0,c_1,n_0$ will be chosen at the end. We shall take

$$
c_1=2^{-13};
$$

the proof gives at least this constant after $c_0$ is chosen sufficiently small and $n_0$ sufficiently large.

#### Small $q$: $2\le q<8$

Run the following two-query test and ignore the remaining query budget. Query two distinct inputs and output $1$ iff their images agree. For $P_1\oplus P_2$, two fixed inputs collide with probability

$$
\Pr[P_1(x)\oplus P_1(x')=P_2(x)\oplus P_2(x')]
=\frac1{N-1},
$$

because the two nonzero differences are independent and uniform on $G\setminus\{0\}$. For a random function the collision probability is $1/N$. Thus the advantage is

$$
\frac1{N-1}-\frac1N=\frac1{N(N-1)}\ge \frac1{N^2}.
$$

Since $q<8$, this is at least $q^3/(8^3 N^2)>2^{-13}q^3/N^2$.

#### Main range: $q\ge 8$

Put

$$
L=T=\lfloor q/4\rfloor,\qquad K=2T+1,\qquad U=N-L.
$$

For $q\ge8$, $L\ge2$ and

$$
L+2T+1=3L+1\le q.
\tag{1}
$$

The algorithm $A_{n,q}$ is:

1. Query $x_1,\dots,x_L$ and measure/store $y_i=f(x_i)$.
2. If the $y_i$'s are not all distinct, output $0$ and stop.
3. Let $S=\{x_1,\dots,x_L\}$ and $Y=\{y_1,\dots,y_L\}$. Run $T$ Grover iterations over $G\setminus S$, marking $x$ iff $f(x)\in Y$. Use two challenge calls per iteration as described above.
4. Measure the Grover register, obtaining $z\in G\setminus S$. Query $f(z)$ once and output $1$ iff $f(z)\in Y$, otherwise output $0$.

This uses at most $L+2T+1\le q$ challenge calls by (1). The list size $L$, the marked-set test, and the diffusion over $G\setminus S$ are all explicitly computable without querying $f$; hence the family is uniform.

Let $D$ denote the event that the list values are distinct. If $D$ holds and

$$
m=m(f,S):=\#\{x\in G\setminus S:f(x)\in Y\},
$$

then by the exact Grover formula the acceptance probability conditioned on $f$ and $S$ is

$$
H(m):=\sin^2\!\bigl(K\theta_m\bigr),\qquad \sin^2\theta_m=\frac mU .
\tag{2}
$$

Thus the acceptance probability under a distribution $\mathcal D$ on $f$ is

$$
A(\mathcal D)=\mathbb E_{\mathcal D}\!\left[1_D H(m)\right].
\tag{3}
$$

We write $F$ for $P_1\oplus P_2$ and $R$ for a uniform random function. We shall prove

$$
A(F)-A(R)\ \ge\ 2^{-13}\frac{q^3}{N^2}
\tag{4}
$$

for all $q\ge8$, which is more than needed.

---

### 2. Two elementary expansions

#### 2.1 Newton expansion of the Grover success function

The function $H(m)$ from (2) is a polynomial in $m$ of degree $K$. We shall need bounds on its Newton coefficients

$$
H(m)=\sum_{a=1}^{K}\alpha_a\binom ma,\qquad \alpha_0=H(0)=0.
\tag{5}
$$

A standard Chebyshev identity gives

$$
\sin^2(K\theta)
=
\sum_{j=1}^{K}
(-1)^{j-1}\frac Kj\binom{K+j-1}{2j-1}4^{j-1}\sin^{2j}\theta .
\tag{6}
$$

Hence, with $x=m/U$,

$$
H(m)=\sum_{j=1}^K b_j\left(\frac mU\right)^j,
\qquad
|b_j|
\le C_1^j\frac{K^{2j}}{(2j)!}
\tag{7}
$$

for an absolute $C_1$. Using $m^j=\sum_{a=0}^j S(j,a)(m)_a$, where $S(j,a)$ are Stirling numbers of the second kind, and $a!S(j,a)\le a^j$, we get

$$
|\alpha_a|
\le
\sum_{j\ge a} |b_j|\,\frac{a!S(j,a)}{U^j}
\le
\sum_{j\ge a}
\frac{(C_1K^2a/U)^j}{(2j)!}.
$$

In our range $a\le K$ and $K\le q\le c_0N^{1/3}$, while $U\ge N/2$. Thus $K^2a/U\le 2q^3/N\le 2c_0^3$. Taking $c_0$ small enough makes $C_1K^2a/U\le1/2$, and the last sum is dominated by its first term:

$$
|\alpha_a|
\le
C_2\,\frac{(C_3K^2a/U)^a}{(2a)!}
\qquad(1\le a\le K).
\tag{8}
$$

Also, since $\arcsin u\ge u$ and $\sin v\ge v/2$ for $0\le v\le1$,

$$
\alpha_1=H(1)
=\sin^2\!\bigl(K\arcsin U^{-1/2}\bigr)
\ge \frac{K^2}{4U}
\tag{9}
$$

once $K^2/U$ is small enough, which again follows from $q\le c_0N^{1/3}$ and large $n$.

#### 2.2 A one-step likelihood-ratio estimate for $F$

Fix distinct domain points. For a transcript $w=(w_1,\dots,w_r)\in G^r$, let

$$
p_F(w)=\Pr[F(x_i)=w_i\ \forall i].
$$

Choose $a_i=P_1(x_i)$. The constraints are that the $a_i$'s are distinct and the $a_i\oplus w_i$'s are distinct. If $A_r(w)$ is the number of admissible $(a_1,\dots,a_r)$, then

$$
p_F(w)=\frac{A_r(w)(N-r)!^2}{N!^2}
=\frac{A_r(w)}{(N)_r^2}.
\tag{10}
$$

Thus the likelihood ratio relative to uniform is

$$
\mathfrak L_r(w):=\frac{p_F(w)}{N^{-r}}
=\frac{N^r A_r(w)}{(N)_r^2}.
\tag{11}
$$

We need how this ratio changes when one more transcript value is appended. Let the current prefix have length $r$, and append a value $z$. Let

$$
c=\#\{i\le r:w_i=z\}.
\tag{12}
$$

For a valid prefix assignment $a=(a_i)$, the new value $u$ must avoid the $r$ used $P_1$-values. In addition, for each previous $i$ with $w_i\ne z$, it must avoid

$$
u\ne a_i\oplus w_i\oplus z.
$$

These $r-c$ forbidden values are distinct, because the previous $a_i\oplus w_i$'s are distinct. Some of them may already be used $P_1$-values; call that number $\eta(a)$. Then the number of admissible $u$'s is

$$
N-r-(r-c)+\eta(a)=N-2r+c+\eta(a).
$$

Averaging over valid prefixes gives

$$
\frac{\mathfrak L_{r+1}(w,z)}{\mathfrak L_r(w)}
=
\frac{N\bigl(N-2r+c+\bar\eta\bigr)}{(N-r)^2},
\tag{13}
$$

where $\bar\eta$ is the expectation of $\eta(a)$ over uniformly random valid prefixes.

We next bound $\bar\eta$. For any prefix of length $r$ arising in our argument, $A_r(w)>0$; indeed, constructing the prefix in order, at step $i$ at most $i$ values are forbidden by $P_1$-injectivity and at most $i$ more by $P_2$-injectivity, so

$$
A_r(w)\ge \prod_{i=0}^{r-1}(N-2i).
\tag{14}
$$

Assume $2r<N/2$, which will hold throughout our range after increasing $n_0$. A term contributing to $\eta$ is specified by a pair $(i,\ell)$ with $w_i\ne z$ and

$$
a_\ell=a_i\oplus w_i\oplus z.
$$

For a fixed such pair, the number of injective assignments satisfying the extra equation is at most $N^{r-1}$. By (14),

$$
\Pr[\text{fixed extra equation}\mid\text{prefix valid}]
\le
\frac{N^{r-1}}{N^r\prod_{s<r}(1-2s/N)}
\le
\frac{e^{2r^2/N}}{N}.
$$

For $r\le q\le c_0N^{1/3}$ and $n$ large, this is at most $2/N$. There are at most $r(r-1)$ pairs, so

$$
0\le \bar\eta\le \frac{2r^2}{N}.
\tag{15}
$$

From (13) and (15) we get two consequences. If $c=0$,

$$
\frac{\mathfrak L_{r+1}}{\mathfrak L_r}
=
1+O\!\left(\frac{r^2}{N^2}\right).
\tag{16}
$$

If $c\ge1$, a short calculation gives

$$
\frac{\mathfrak L_{r+1}}{\mathfrak L_r}
=
1+\frac cN+O\!\left(\frac{r^2}{N^2}\right).
\tag{17}
$$

Indeed,

$$
\frac{N(N-2r+c)}{(N-r)^2}-\Bigl(1+\frac cN\Bigr)
=
\frac{r\bigl(c(2N-r)-rN\bigr)}{N(N-r)^2},
$$

whose absolute value is $O(r^2/N^2)$ for $2r<N$, and the $\bar\eta$-term contributes $O(r^2/N^2)$ by (15).

---

### 3. Moment comparison for the measured list

Recall that our algorithm aborts unless $D$ holds, where $D$ says that the stored list values are distinct. Define, for $a\ge0$,

$$
M_a(\mathcal D):=\mathbb E_{\mathcal D}\!\left[1_D\binom ma\right].
$$

For the random function, conditionally on $D$,

$$
m\sim \operatorname{Bin}(U,L/N),
$$

so

$$
M_a(R)
=
\Pr_R[D]\binom Ua\left(\frac LN\right)^a
=
\frac{(N)_L}{N^L}\binom Ua\left(\frac LN\right)^a.
\tag{18}
$$

In particular,

$$
M_a(R)\le \frac{L^a}{a!}.
\tag{19}
$$

Also, for $n$ large,

$$
\Pr_R[D]=\frac{(N)_L}{N^L}\ge\frac12,\qquad U\ge\frac N2,
$$

and hence

$$
M_1(R)=U\Pr_R[D]\frac LN\ge \frac L4.
\tag{20}
$$

We now compare $M_a(F)$ and $M_a(R)$. Fix a distinct list transcript $y=(y_1,\dots,y_L)$. For fixed $a$, choose $a$ outside positions and let $z=(z_1,\dots,z_a)$ be their transcript values. Conditionally on $D$ and on $y$, under $R$ every $z_j$ is uniform on $G$; under $F$, the density relative to $R$ is

$$
\frac{\mathfrak L_{L+a}(y,z)}{\mathfrak L_L(y)}.
$$

Append the outside values in order. At step $j$, let $c_j$ be the number of previous transcript values equal to $z_j$. Since the list is distinct and every $z_j\in\{y_1,\dots,y_L\}$,

$$
s:=\sum_{j=1}^a c_j
$$

is exactly the number of equal pairs in the full transcript $(y,z)$. By (17),

$$
\frac{\mathfrak L_{L+a}(y,z)}{\mathfrak L_L(y)}
=
\prod_{j=1}^a\left(1+\frac{c_j}{N}+O\!\left(\frac{(L+a)^2}{N^2}\right)\right).
$$

In our range the sum of the absolute error terms is small (because $a(L+a)\le q^2=o(N)$ and $a(L+a)^2/N^2=O(q^3/N^2)=o(1)$). Expanding the product,

$$
\frac{\mathfrak L_{L+a}(y,z)}{\mathfrak L_L(y)}
=
1+\frac{s}{N}
+
O\!\left(\frac{a(L+a)^2+s^2}{N^2}\right).
\tag{21}
$$

Now average over $z$ uniform on $\{y_1,\dots,y_L\}^a$, as required for $\mathbb E[\binom ma\mid y]$. Under this distribution,

$$
s
=
a+\sum_{1\le i<j\le a}\mathbf 1[z_i=z_j],
$$

so

$$
\mu_a:=\mathbb E[s]
=
a+\binom a2\frac1L.
\tag{22}
$$

Also $s\le a+\binom a2\le a^2$, hence

$$
\mathbb E[s^2]\le a^4.
\tag{23}
$$

Therefore

$$
\mathbb E_F\!\left[\binom ma\mid y\right]
=
\mathbb E_R\!\left[\binom ma\mid y\right]
\left(
1+\frac{\mu_a}{N}
+
O\!\left(\frac{a(L+a)^2+a^4}{N^2}\right)
\right).
\tag{24}
$$

The error bound is uniform in the distinct list transcript $y$.

It remains to include the list density itself. For distinct $y$, applying (16) repeatedly from the empty transcript gives

$$
\mathfrak L_L(y)
=
1+O\!\left(\frac{L^3}{N^2}\right).
\tag{25}
$$

Combining (24) with (25) and integrating over $y$ under $R$,

$$
M_a(F)
=
M_a(R)
\left(
1+\frac{\mu_a}{N}
+
O\!\left(
\frac{L^3+a(L+a)^2+a^4}{N^2}
\right)
\right).
\tag{26}
$$

Since $T=L$, we have $a\le K=2L+1\le3L$. Hence $\mu_a\asymp a$; more precisely

$$
a\le \mu_a\le
a+\frac a2\cdot\frac aL
\le \frac52 a.
\tag{27}
$$

Also, in the permitted range,

$$
\frac{L^3}{N}\le q^3/N\le c_0^3,\qquad
\frac{(L+a)^2}{N}\le q^2/N\le c_0^2N^{-1/3},\qquad
\frac{a^3}{N}\le q^3/N\le c_0^3.
$$

Choose $c_0$ sufficiently small and then $n_0$ sufficiently large so that the error term in (26) is at most $\mu_a/(4N)$ in absolute value for every $1\le a\le K$. Then

$$
M_a(F)-M_a(R)
=
M_a(R)\frac{\mu_a}{N}(1+\varepsilon_a),
\qquad |\varepsilon_a|\le\frac14.
\tag{28}
$$

In particular,

$$
M_1(F)-M_1(R)\ge \frac{M_1(R)}{2N},
\tag{29}
$$

and, for all $1\le a\le K$,

$$
\left|M_a(F)-M_a(R)\right|
\le
C_4\,M_a(R)\frac aN.
\tag{30}
$$

---

### 4. Summing the Newton expansion

Put

$$
Y:=\frac{K^2L}{U}.
$$

In our range $U\ge N/2$, $K\le q$, and $L\le q$, hence

$$
Y\le \frac{2q^3}{N}\le 2c_0^3.
\tag{31}
$$

We choose $c_0$ small enough so that all applications of (8) and so that $C\,Y\le 2^{-12}$ for the absolute constant $C$ appearing below.

Using (3), (5), and the definitions of $M_a$,

$$
A(F)-A(R)
=
\sum_{a=1}^{K}\alpha_a\bigl(M_a(F)-M_a(R)\bigr).
\tag{32}
$$

The $a=1$ term is positive. By (9), (29), and (20),

$$
\alpha_1(M_1(F)-M_1(R))
\ge
\frac{K^2}{4U}\cdot\frac{M_1(R)}{2N}
\ge
\frac{K^2}{4U}\cdot\frac{L}{8N}
=
\frac{Y}{32N}.
\tag{33}
$$

For $a\ge2$, combine (8), (19), (27), and (30):

$$
\begin{aligned}
\left|\alpha_a(M_a(F)-M_a(R))\right|
&\le
C_2\frac{(C_3K^2a/U)^a}{(2a)!}
\cdot
C_4\frac1N\frac{L^a}{a!}a \\
&=
\frac{C_5}{N}\,
(C_6Y)^a\,
\frac{a^{a+1}}{(2a)!\,a!}.
\end{aligned}
\tag{34}
$$

The series

$$
\sum_{a\ge2}\frac{C_6^a a^{a+1}}{(2a)!\,a!}
$$

converges (e.g. by Stirling's formula). Since $C_6Y\le1/2$, (34) gives

$$
\sum_{a=2}^{K}
\left|\alpha_a(M_a(F)-M_a(R))\right|
\le
C_7\frac{Y^2}{N}.
\tag{35}
$$

Choosing $c_0$ so small that $C_7Y\le 1/64$, the right side of (35) is at most $Y/(64N)$. Therefore, from (32) and (33),

$$
A(F)-A(R)\ge
\frac{Y}{32N}-\frac{Y}{64N}
=
\frac{Y}{64N}
\ge
\frac{K^2L}{64N^2}.
\tag{36}
$$

Here we used $Y=K^2L/U\ge K^2L/N$.

Finally, for $q\ge8$, $L=\lfloor q/4\rfloor\ge q/8$ and

$$
K=2T+1\ge 2L\ge \frac q4.
$$

Thus

$$
K^2L\ge \left(\frac q4\right)^2\frac q8=\frac{q^3}{128}.
$$

Equation (36) yields

$$
A(F)-A(R)\ge \frac1{8192}\frac{q^3}{N^2}.
$$

Since $2^{-13}=1/8192$, this proves the desired lower bound for $q\ge8$ with $c_1=2^{-13}$. The small-$q$ case handled at the beginning also satisfies the same bound.

---

### 5. Choice of constants and conclusion

All estimates above used only absolute constants. Choose $c_0>0$ so small that:

* $C K^2a/U\le1/2$ for all $a\le K$, which follows from $K^2a/U\le2q^3/N\le2c_0^3$;
* $C_7Y\le1/64$, again implied by $Y\le2c_0^3$;
* the error term in (26) is at most $\mu_a/(4N)$, using $q^3/N\le c_0^3$.

Then choose $n_0$ so large that for all $n\ge n_0$:

* $2(c_0N^{1/3})<N/2$, so the product bounds such as (14) are valid;
* $q^2/N\le c_0^2N^{-1/3}$ is small enough for the same error comparison and for $K^2/U\le1$;
* $\Pr_R[D]\ge1/2$ and $U\ge N/2$.

With these choices, for every $n\ge n_0$ and every

$$
2\le q\le \lfloor c_0N^{1/3}\rfloor
$$

the explicitly described algorithm $A_{n,q}$ uses at most $q$ challenge oracle calls and satisfies

$$
\operatorname{Adv}_n(A_{n,q})
\ge
c_1\frac{q^3}{N^2}
\qquad\text{with}\qquad
c_1=2^{-13}.
$$

Hence the answer is **yes**.

## Source

Wonseok Choi, Minki Hhan, and Junyoung Jang, *Quantum Security of XOR of Permutations via Fourier Analysis*, **arXiv:2609.34413v1** (2026), **§1.3 and Table 1, printed pp. 6–7**, and **Appendix A, printed pp. 39–41** (PDF pp. 8–9 and 41–43 of STOC 2027 submission #815).

[STOC submission PDF, Table 1](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/815.pdf#page=9) · [arXiv record](https://arxiv.org/abs/2609.34413v1)
