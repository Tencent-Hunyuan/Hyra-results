# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-fc47beec5c40bd48)

<!-- hyra:body -->
Let $\lambda\in[0,1]$ and $\mu=1-\lambda$. The endpoint cases $\lambda=0$ and $\lambda=1$ are trivial, so assume $0<\lambda<1$.

We first prove the assertion for finite unions of half-open boxes. A half-open box means a set $\prod_{i=1}^d[a_i,b_i)$ with $a_i<b_i$. Let $A$ and $B$ be finite disjoint unions of such boxes, with positive volume. We induct on $N=N_A+N_B$, where $N_A,N_B$ are the numbers of boxes in some chosen disjoint representations.

For the base $N=2$, both $A$ and $B$ are boxes. Translating does not change either side of the desired inequality, so write

$$
A=\prod_{i=1}^d[0,a_i),\qquad B=\prod_{i=1}^d[0,b_i),
$$

with $a_i,b_i>0$. Put $A_0=(\prod_i a_i)^{1/d}$ and $B_0=(\prod_i b_i)^{1/d}$. Then

$$
|\lambda A+\mu B|
=\prod_{i=1}^d(\lambda a_i+\mu b_i).
$$

Expanding,

$$
\prod_i(\lambda a_i+\mu b_i)
=\sum_{k=0}^d\lambda^k\mu^{d-k}
\sum_{\substack{S\subset\{1,\dots,d\}\\ |S|=k}}
\Bigl(\prod_{i\in S}a_i\Bigr)\Bigl(\prod_{i\notin S}b_i\Bigr).
$$

For fixed $k$, arithmetic-geometric mean gives

$$
\frac1{\binom dk}\sum_{|S|=k}
\Bigl(\prod_{i\in S}a_i\Bigr)\Bigl(\prod_{i\notin S}b_i\Bigr)
\ge
\left[
\prod_{|S|=k}
\Bigl(\prod_{i\in S}a_i\Bigr)\Bigl(\prod_{i\notin S}b_i\Bigr)
\right]^{1/\binom dk}.
$$

Each $a_i$ occurs in $\binom{d-1}{k-1}$ of the products, and each $b_i$ occurs in $\binom{d-1}{k}$ of them. Since

$$
\frac{\binom{d-1}{k-1}}{\binom dk}=\frac{k}{d},
\qquad
\frac{\binom{d-1}{k}}{\binom dk}=\frac{d-k}{d},
$$

the right-hand side equals $A_0^kB_0^{d-k}$. Hence

$$
|\lambda A+\mu B|
\ge\sum_{k=0}^d\binom dk\lambda^k\mu^{d-k}A_0^kB_0^{d-k}
=(\lambda A_0+\mu B_0)^d,
$$

which is the desired inequality for boxes.

Now suppose $N>2$. By symmetry in $A,B$ and $\lambda,\mu$, assume $N_A>1$. Choose two boxes $Q_1,Q_2$ in the representation of $A$. Since $Q_1,Q_2$ are disjoint half-open boxes, there are a coordinate $j$ and a number $h$ such that $Q_1\subset\{x_j<h\}$ and $Q_2\subset\{x_j\ge h\}$, after swapping the two boxes if necessary. Split

$$
A_-=\{x\in A:x_j<h\},\qquad A_+=\{x\in A:x_j\ge h\}.
$$

Both sets are finite unions of half-open boxes, both have positive volume, and each representation uses fewer than $N_A$ boxes. Let

$$
\theta=\frac{|A_-|}{|A|}\in(0,1).
$$

For $B$, the function

$$
t\mapsto \frac{|\{y\in B:y_j<t\}|}{|B|}
$$

is continuous and increases from $0$ to $1$, so choose $h'$ with

$$
\frac{|\{y\in B:y_j<h'\}|}{|B|}=\theta.
$$

Set

$$
B_-=\{y\in B:y_j<h'\},\qquad B_+=\{y\in B:y_j\ge h'\}.
$$

Each of $B_-,B_+$ has a representation using at most $N_B$ boxes, and

$$
|B_-|=\theta|B|,\qquad |B_+|=(1-\theta)|B|.
$$

For each sign, the total number of boxes in the pair $(A_\pm,B_\pm)$ is strictly smaller than $N$. Thus the induction hypothesis applies:

$$
|\lambda A_\pm+\mu B_\pm|
\ge
\left(\lambda |A_\pm|^{1/d}+\mu |B_\pm|^{1/d}\right)^d.
$$

The two sets

$$
C_-:=\lambda A_-+\mu B_-,
\qquad
C_+:=\lambda A_++\mu B_+
$$

are contained in $C:=\lambda A+\mu B$. They are disjoint, because every point of $C_-$ has $j$-th coordinate $<\lambda h+\mu h'$, while every point of $C_+$ has $j$-th coordinate $\ge\lambda h+\mu h'$. Therefore

$$
|C|\ge |C_-|+|C_+|.
$$

Writing $A_{\mathrm{vol}}=|A|^{1/d}$, $B_{\mathrm{vol}}=|B|^{1/d}$, the induction bounds and the common volume ratio give

$$
|C_-|\ge \theta\bigl(\lambda A_{\mathrm{vol}}+\mu B_{\mathrm{vol}}\bigr)^d,
\qquad
|C_+|\ge (1-\theta)\bigl(\lambda A_{\mathrm{vol}}+\mu B_{\mathrm{vol}}\bigr)^d.
$$

Adding proves

$$
|C|^{1/d}\ge \lambda |A|^{1/d}+\mu |B|^{1/d}.
$$

This completes the proof for finite unions of half-open boxes.

Now let $K,L\subset\mathbb R^d$ be compact convex sets with positive volume. Choose interior points $p\in\operatorname{int}K$ and $q\in\operatorname{int}L$. Choose $r_K,r_L>0$ such that $B(p,r_K)\subset K$ and $B(q,r_L)\subset L$. For $t\in(0,1)$, set

$$
K_t=p+t(K-p),\qquad L_t=q+t(L-q).
$$

Then $K_t\subset\operatorname{int}K$ and $L_t\subset\operatorname{int}L$. Indeed, if $z\in K$, then $w=p+t(z-p)$ satisfies

$$
w+B(0,(1-t)r_K)=t z+(1-t)B(p,r_K)\subset K.
$$

The analogous statement holds for $L_t$.

Fix such a $t$. Choose a grid side length $\rho>0$ with $\sqrt d\,\rho<\min\{(1-t)r_K,(1-t)r_L\}$. Let $A_\rho$ be the union of all half-open grid boxes of side $\rho$ whose closure meets $K_t$. If a grid box $Q$ meets $K_t$ at some $x$, then every point of $\overline Q$ lies within distance $\sqrt d\,\rho<(1-t)r_K$ of $x$, so $\overline Q\subset K$. Hence $A_\rho\subset K$. Also $K_t\subset A_\rho$, because every point of $K_t$ lies in some grid box whose closure meets $K_t$. Thus $A_\rho$ is a finite union of half-open boxes and

$$
A_\rho\subset K,\qquad |A_\rho|\ge |K_t|=t^d|K|.
$$

Similarly, using $L_t$, we obtain a finite union $B_\rho\subset L$ with $|B_\rho|\ge t^d|L|$.

Applying the finite-union result to $A_\rho,B_\rho$,

$$
|\lambda K+\mu L|^{1/d}
\ge |\lambda A_\rho+\mu B_\rho|^{1/d}
\ge \lambda |A_\rho|^{1/d}+\mu |B_\rho|^{1/d}
\ge t\bigl(\lambda |K|^{1/d}+\mu |L|^{1/d}\bigr).
$$

Letting $t\uparrow1$ gives the desired inequality for $K,L$.
<!-- hyra:end-body -->
