# HYM055 · Removing normality from monotone convergence in separable ordered Banach spaces

*HY4*

## Problem

Let $X$ be a separable real Banach space, and let $X_+\subset X$ be a closed convex cone satisfying

$$
X_+\cap(-X_+)=\{0\}.
$$

Define $x\le y$ by $y-x\in X_+$. Suppose that every increasing sequence in $X$ which is bounded above in this order has a supremum in $X$.

Must every such sequence converge in norm to its supremum? That is, does

$$
x_1\le x_2\le\cdots\le u,\qquad u\in X,
$$

always imply

$$
\left\|x_n-\sup_{k\ge1}x_k\right\|\longrightarrow0?
$$

Equivalently, can normality of the cone be removed from Theorem 3.1 of the source? A cone is normal if there exists a finite constant $M$ such that

$$
0\le x\le y\quad\Longrightarrow\quad\|x\|\le M\|y\|.
$$

Neither normality nor a vector-lattice structure is assumed here, and the cone is not required to generate $X$.

## Solution

**Answer: yes.** In fact, the normality assumption is not needed at all: under the sequential-supremum hypothesis, normality follows automatically. This remains true without separability and without any lattice or generating assumption.

The source theorem is J. Glück, *Increasing sequences in ordered Banach spaces — New theorems and open problems*, J. Math. Anal. Appl. **551** (2025), no. 2, art. 129694, DOI `10.1016/j.jmaa.2025.129694` (also arXiv:2409.19768), Theorem 3.1. Immediately after that theorem, Glück states as Open Problem 3.2 whether normality is redundant and, more generally, whether the sequential-supremum hypothesis already forces normality. The following proposition answers that question affirmatively.

We use the closed graph theorem: a linear operator between Banach spaces whose graph is closed is bounded; see, for example, W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, Chapter 2.

---

### 1. Normality is automatic

Write $K=X_+$.

#### Proposition

Let $X$ be a real Banach space ordered by a closed pointed cone $K$. Assume

$$
\tag{P}
\text{every increasing sequence in }X\text{ which is bounded above has a supremum.}
$$

Then $K$ is normal: there is $M<\infty$ such that

$$
0\le x\le y\quad\Longrightarrow\quad \|x\|\le M\|y\|.
$$

#### Proof

Suppose, towards a contradiction, that $K$ is not normal. Then for every $n$ there exist $p_n,q_n\in X$ such that

$$
0\le p_n\le q_n,\qquad \|p_n\|>n\|q_n\|.
$$

Necessarily $q_n\ne0$. Set

$$
u_n:=\frac{q_n}{\|q_n\|},\qquad z_n:=\frac{p_n}{\|q_n\|}.
$$

Then

$$
0\le z_n\le u_n,\qquad \|u_n\|=1,\qquad \|z_n\|>n. \tag{1}
$$

For $\alpha=(\alpha_k)\in \ell^1_+$, define

$$
T\alpha
  := \sup_N \sum_{k=1}^N \alpha_k z_k.
$$

This is well-defined by (P): the finite partial sums increase, and they are bounded above by

$$
U_\alpha:=\sum_{k=1}^\infty \alpha_k u_k,
$$

because the series defining $U_\alpha$ converges absolutely in norm and

$$
0\le \sum_{k=1}^N\alpha_k z_k\le \sum_{k=1}^N\alpha_k u_k\le U_\alpha .
$$

Here the last inequality uses the closedness of $K$. Also $T\alpha\ge0$.

Since all $\alpha_k$ are nonnegative, $T\alpha$ is equally the supremum of the larger directed family of all finite-support sums

$$
\sum_{k\in F}\alpha_k z_k\qquad(F\subset\mathbb N\text{ finite}),
$$

because every such sum is dominated by an initial partial sum, and every initial partial sum is itself one of these finite sums.

We next check that $T$ is additive on $\ell^1_+$. Let $\alpha,\beta\in\ell^1_+$. First, $T\alpha+T\beta$ is an upper bound for all initial partial sums of $\alpha+\beta$, hence

$$
T(\alpha+\beta)\le T\alpha+T\beta. \tag{2}
$$

For the reverse inequality, put $W:=T(\alpha+\beta)$. If $E,F\subset\mathbb N$ are finite, then

$$
\sum_{k\in E}\alpha_kz_k+\sum_{k\in F}\beta_kz_k
\le
\sum_{k\in E\cup F}(\alpha_k+\beta_k)z_k
\le W.
$$

Fixing $F$ and taking the supremum over all finite $E$ gives

$$
T\alpha+\sum_{k\in F}\beta_kz_k\le W.
$$

Taking now the supremum over all finite $F$ gives

$$
T\alpha+T\beta\le W=T(\alpha+\beta). \tag{3}
$$

Thus equality holds in (2). Positive homogeneity $T(c\alpha)=cT\alpha$ for $c\ge0$ is immediate from the definition of a supremum. Consequently the formula

$$
T\gamma:=T\gamma^+-T\gamma^-\qquad(\gamma\in\ell^1)
$$

gives a well-defined linear extension of $T$ to all of $\ell^1$. Indeed, if $\gamma=a-b=c-d$ with $a,b,c,d\in\ell^1_+$, then $a+d=c+b$, so additivity on $\ell^1_+$ yields $Ta+Td=Tc+Tb$, hence $Ta-Tb=Tc-Td$. Linearity follows directly from this representation.

We now prove that this linear operator has closed graph. Let $\alpha^m\to\alpha$ in $\ell^1$, and suppose $T\alpha^m\to x$ in $X$. Put

$$
\delta^m:=\alpha^m-\alpha,\qquad 
U_m:=\sum_{k=1}^\infty |\delta^m_k|u_k.
$$

Since $\|u_k\|=1$,

$$
\|U_m\|\le \sum_k|\delta^m_k|=\|\delta^m\|_1\longrightarrow0. \tag{4}
$$

For every $m$, positivity of $T$ and the defining bound give

$$
0\le T(\delta^{m,+})\le \sum_k\delta^{m,+}_k u_k\le U_m,
\qquad
0\le T(\delta^{m,-})\le \sum_k\delta^{m,-}_k u_k\le U_m.
$$

Hence

$$
U_m-T\delta^m
=
\bigl(U_m-T(\delta^{m,+})\bigr)+T(\delta^{m,-})\in K,
$$

and similarly

$$
U_m+T\delta^m
=
\bigl(U_m-T(\delta^{m,-})\bigr)+T(\delta^{m,+})\in K.
$$

Using linearity of $T$,

$$
T\alpha+U_m-T\alpha^m=U_m-T\delta^m\in K,
$$

and

$$
T\alpha^m+U_m-T\alpha=U_m+T\delta^m\in K.
$$

Letting $m\to\infty$ and using (4), the closedness of $K$ gives

$$
T\alpha-x\in K,\qquad x-T\alpha\in K.
$$

Since $K\cap(-K)=\{0\}$, $x=T\alpha$. Thus $T:\ell^1\to X$ has closed graph.

By the closed graph theorem, $T$ is bounded. But $Te_n=z_n$, while $\|e_n\|_1=1$ and $\|z_n\|>n$ by (1). Contradiction. Therefore $K$ must be normal. $\square$

---

### 2. Conclusion in the separable case

We now invoke Glück’s Theorem 3.1:

> **Glück, Theorem 3.1.** Let $X$ be a separable ordered Banach space with closed pointed normal cone. If every increasing order-bounded sequence in $X$ has a supremum, then every increasing order-bounded sequence is norm convergent.

For an increasing sequence, order-boundedness is the same as boundedness above, because $x_1$ is a lower bound. In the problem, the hypotheses give separability, closedness, pointedness, and (P); the proposition just proved gives normality. Hence all hypotheses of Glück’s theorem are satisfied, so every sequence

$$
x_1\le x_2\le\cdots\le u
$$

is norm convergent.

Finally, the norm limit is necessarily its order supremum. Indeed, suppose $\|x_n-y\|\to0$. For fixed $m$,

$$
y-x_m=\lim_{n\to\infty}(x_n-x_m)\in K,
$$

because $x_n-x_m\in K$ for $n\ge m$ and $K$ is closed. Thus $y$ is an upper bound of $(x_n)$. If $u$ is any upper bound, then

$$
u-y=\lim_{n\to\infty}(u-x_n)\in K,
$$

so $y\le u$. Hence $y$ is the least upper bound. Since the supremum exists by hypothesis and is unique by pointedness,

$$
y=\sup_{n\ge1}x_n.
$$

Therefore

$$
\boxed{\left\|x_n-\sup_{k\ge1}x_k\right\|\to0.}
$$

So normality can indeed be removed from Theorem 3.1; more strongly, under the sequential-supremum hypothesis it is automatic.

## Source

Jochen Glück, *Increasing sequences in ordered Banach spaces — new theorems and open problems*, **arXiv:2409.19768v1**, **Open Problem 3.2(2), PDF p. 10**, together with Theorem 3.1, p. 9. Published in **Journal of Mathematical Analysis and Applications 551(2) (2025), 129694**.

[Open Problem 3.2(2) (PDF, p. 10)](https://arxiv.org/pdf/2409.19768v1#page=10) · [arXiv:2409.19768v1](https://arxiv.org/abs/2409.19768v1) · [Journal article](https://doi.org/10.1016/j.jmaa.2025.129694)
