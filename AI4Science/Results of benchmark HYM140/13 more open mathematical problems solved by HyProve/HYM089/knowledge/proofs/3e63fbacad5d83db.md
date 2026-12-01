# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-3e63fbacad5d83db)

<!-- hyra:body -->
Let $A_1$ and $M_0$ be the constants from fact `fae88e4bc2099d18`, and enlarge $M_0$ below where needed. Write $\epsilon=A^{-1}$. For fixed $p$ and $A\ge A_1$, that fact gives a rescaled admissible path $z:[0,T]\to\mathbb R^2$,

$$
\dot z(s)=V(z(s))+\epsilon a(s),\qquad |a(s)|\le1,
$$

with $z(T)=z(0)+D_p$, where $D_p$ is the period displayed in that fact, and with

$$
T\le
\begin{cases}
2L+2\log(8/\pi)+M_0A^{-1/2},&p_1p_2\ne0,\\
4L+4\log(8/\pi)+M_0A^{-1/2},&p_1p_2=0.
\end{cases}
\tag{1}
$$

The same fact gives

$$
p\cdot D_p=
\begin{cases}
\pi S,&p_1p_2\ne0,\\
2\pi S,&p_1p_2=0.
\end{cases}
\tag{2}
$$

Convert $z$ to original time by $X(\tau)=z(A\tau)$ for $0\le\tau\le T/A$. Then

$$
\dot X(\tau)=A V(X(\tau))+a(A\tau),
$$

so $X$ is admissible for H1. Put $q=z(0)$. For each integer $n\ge1$ define a path $X_n$ on $[0,nT/A]$ by concatenating translates of $X$: for $0\le k\le n-1$ and $kT/A\le\tau\le(k+1)T/A$,

$$
X_n(\tau)=X(\tau-kT/A)-(n-k)D_p.
$$

This is admissible because $D_p$ is a period of $V$, as stated in fact `fae88e4bc2099d18`. It satisfies

$$
X_n(0)=q-nD_p,\qquad X_n(nT/A)=q.
$$

By H1,

$$
G\left(q,\frac{nT}{A}\right)
\le p\cdot(q-nD_p)
= p\cdot q-n\,p\cdot D_p.
$$

Let $n\to\infty$ along these times. Hypothesis H2 allows the limit at the base point $q$ to be identified with $\overline H(p,A)$, hence

$$
\overline H(p,A)
=
-\lim_{t\to\infty}\frac{G(q,t)}t
\ge
-\liminf_{n\to\infty}
\frac{G(q,nT/A)}{nT/A}
\ge
\frac{A\,p\cdot D_p}{T}. \tag{3}
$$

If $p_1p_2\ne0$, then $p\cdot D_p=\pi S$ by (2), and (1) gives

$$
\overline H(p,A)\ge
\frac{A\pi S}{2L+2\log(8/\pi)+M_0A^{-1/2}}.
$$

If $p_1p_2=0$, then $p\cdot D_p=2\pi S$ and

$$
\overline H(p,A)\ge
\frac{2A\pi S}{4L+4\log(8/\pi)+M_0A^{-1/2}}
=
\frac{A\pi S}{2L+2\log(8/\pi)+(M_0/2)A^{-1/2}}.
$$

Thus both cases satisfy the displayed lower bound after replacing $M_0$ by $M=M_0$. The denominator is positive for large $A$, so $\overline H(p,A)>0$. Inverting the displayed inequality and subtracting $2L$ gives

$$
B_A(p)=\frac{A\pi S}{\overline H(p,A)}-2L
\le 2\log(8/\pi)+M A^{-1/2},
$$

with $M$ uniform over $p$. The proof used H1 and H2 only as explicitly stated hypotheses.
<!-- hyra:end-body -->
