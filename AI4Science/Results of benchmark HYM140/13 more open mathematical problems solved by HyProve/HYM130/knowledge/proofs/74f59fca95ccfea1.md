# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-74f59fca95ccfea1)

<!-- hyra:body -->
Proof. Write $x=(x_1,\dots,x_m)\in\mathbb R^{d_1}\oplus\cdots\oplus\mathbb R^{d_m}$, and put $\Phi_j(y):=q_j(|y|)^{-2}$ for $y\in\mathbb R^{d_j}$. We first record three consequences of the cited predecessors.

For fixed $j$, the radiality of $\nu_j$ implies

$$
q_j(r)=\frac{\int_r^\infty s^{d_j-1}e^{-W_j(s\theta)}ds}
{\int_0^\infty s^{d_j-1}e^{-W_j(s\theta)}ds}
$$

for every $\theta\in S^{d_j-1}$, because the angular factor cancels. Thus the directional gauge of predecessor $33506aeeca2db43a$ for $\nu_j$ is exactly $\Phi_j$. That predecessor therefore gives two facts: if $Y_j\sim\nu_j$, then $\Phi_j(Y_j)$ has law

$$
\mathbb P(\Phi_j(Y_j)\le\lambda)=
\begin{cases}0,&\lambda<1,\\
1-\lambda^{-1/2},&\lambda\ge1,
\end{cases}
$$

and, with $R_j(y)=\langle\nabla W_j(y),y\rangle$,

$$
R_j(y)\le2d_j\,\Phi_j(y)^{1/2}\qquad(y\in\mathbb R^{d_j}).
$$

It also gives continuity of $q_j$, strict decrease from $1$ to $0$, and Borel measurability of $\Phi_j$. Predecessor $a64ebba9356ac6ee$ gives that each $\Phi_j$ is symmetric and convex. Predecessor $3a4652a67ce6fee9$, applied in dimension $d_j$ to $\nu_j$, gives

$$
\|\nabla W_j(y)\|_2\le12d_j+2R_j(y)\le12d_j+4d_j\Phi_j(y)^{1/2}.
$$

Set $L:=M(c)n^2=\frac{9}{(1-c)^2}n^2$. Since every $\Phi_j$ is convex and continuous, the function $x\mapsto\sum_jd_j^2\Phi_j(x_j)$ is convex and continuous. Since $q_j(r)\to0$ as $r\to\infty$, each $\Phi_j(r)\to\infty$; hence the sublevel

$$
A_n=\left\{x:\sum_jd_j^2\Phi_j(x_j)\le L\right\}
$$

is bounded and closed, therefore compact. It is symmetric because every $\Phi_j$ is symmetric. Thus $A_n$ is a compact symmetric convex Borel set.

We prove $\mu(A_n)\ge c$. Let $X=(X_1,\dots,X_m)\sim\mu$, with independent coordinates $X_j\sim\nu_j$, and set $Z_j:=d_j^2\Phi_j(X_j)$. From the displayed law,

$$
\mathbb P(Z_j>t)=\mathbb P\left(\Phi_j(X_j)>\frac{t}{d_j^2}\right)
=\begin{cases}1,&0\le t<d_j^2,\\
d_j\,t^{-1/2},&t\ge d_j^2.
\end{cases}
$$

Because $M(c)>1$ and $d_j\le n$, we have $L>d_j^2$. Let $Z_j':=\min\{Z_j,L\}$. For each $j$,

$$
\mathbb E Z_j'
=\int_0^L\mathbb P(Z_j>t)\,dt
=d_j^2+\int_{d_j^2}^L d_jt^{-1/2}\,dt
=2d_j\sqrt L-d_j^2
\le2d_j\sqrt L.
$$

Hence

$$
\sum_{j=1}^m\mathbb E Z_j'\le2\sqrt L\sum_jd_j=2\sqrt L\,n.
$$

If $\sum_jZ_j>L$, then either $Z_j>L$ for some $j$, or else all $Z_j'=Z_j$ and $\sum_jZ_j'>L$. Therefore

$$
\begin{aligned}
\mathbb P\left(\sum_jZ_j>L\right)
&\le \sum_j\mathbb P(Z_j>L)+\mathbb P\left(\sum_jZ_j'>L\right)\\
&\le \sum_j\frac{d_j}{\sqrt L}+\frac{\sum_j\mathbb E Z_j'}{L}\\
&\le \frac{n}{\sqrt L}+\frac{2n}{\sqrt L}
=\frac{3n}{\sqrt L}
=\frac{3}{\sqrt{M(c)}}=1-c.
\end{aligned}
$$

Thus $\mu(A_n)=\mathbb P(\sum_jZ_j\le L)\ge c$.

It remains to bound the Euclidean score on $A_n$. For $x=(x_1,\dots,x_m)\in A_n$,

$$
\|\nabla V_\mu(x)\|_2^2=\sum_j\|\nabla W_j(x_j)\|_2^2.
$$

Using the blockwise consequence of predecessor $3a4652a67ce6fee9$ and Minkowski's inequality in $\mathbb R^m$,

$$
\begin{aligned}
\|\nabla V_\mu(x)\|_2
&\le
\left(\sum_j\left(12d_j+4d_j\Phi_j(x_j)^{1/2}\right)^2\right)^{1/2}\\
&\le
12\left(\sum_jd_j^2\right)^{1/2}
+4\left(\sum_jd_j^2\Phi_j(x_j)\right)^{1/2}\\
&\le12n+4\sqrt L
=\left(12+\frac{12}{1-c}\right)n,
\end{aligned}
$$

because $\sum_jd_j=n$ gives $(\sum_jd_j^2)^{1/2}\le n$, and $x\in A_n$ gives the bound by $L$. This proves the theorem.
<!-- hyra:end-body -->
