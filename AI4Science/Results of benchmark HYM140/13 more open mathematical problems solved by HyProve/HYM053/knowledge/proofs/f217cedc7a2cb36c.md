# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-f217cedc7a2cb36c)

<!-- hyra:body -->
Proof. Active facts $fd079979041d7a43$ and $2da73c87fc8e84ba$, specialized to $s=m$, give the existence and uniqueness of $G$, its real coefficients, $\deg G=n$, $a_n\ne0$, $|E|=n+1$, and $G(\zeta)\ne0$ for every $\zeta\in\mathbb T$. Since $F(0)=1$, the maximum-modulus principle gives $M\ge1>0$. Thus $w=1\notin E$, because $F(1)=0$; at every $\zeta\in E$ we have $(1-\zeta)^m\ne0$.

Step 1: active contacts have multiplicity one as circle points of the defect. Since $G$ has real coefficients, there is a real polynomial $R$ of degree at most $n$ such that $R(\cos\theta)=G(e^{i\theta})G(e^{-i\theta})$ for $w=e^{i\theta}$. Put $C:=M^2/2^m$ and, for $-1\le x<1$,

$$
Q(x):=R(x)-C(1-x)^{-m}.
$$

The inequality $|F(e^{i\theta})|^2\le M^2$ says $Q(x)\le0$ on $[-1,1)$, and $x\in[-1,1)$ is the cosine of an active point exactly when $Q(x)=0$. The point $x=1$ is not active. Since $\deg R\le n$,

$$
Q^{(n+1)}(x)=-C(m)_{n+1}(1-x)^{-m-n-1},
$$

where $(m)_{n+1}=m(m+1)\cdots(m+n)>0$; hence $Q^{(n+1)}$ has no zero on any interval $[-1,b]$ with $b<1$. Let $x_1<\cdots<x_r$ be the active points in $(-1,1)$, with multiplicities $\mu_i$; write $\epsilon=1$ if $-1$ is active and $\epsilon=0$ otherwise, and in the former case let its multiplicity be $\kappa\ge1$. Define $\widetilde N:=\sum_i\mu_i+\epsilon\kappa$. Each $\mu_i$ is finite, even, and at least $2$, because $Q\le0$ near an interior zero and $Q\not\equiv0$. Choose $b<1$ larger than all active $x_i$. The following elementary Rolle lemma holds: if $f\in C^r[a,b]$ has $r+1$ zeros on $[a,b]$, counted with actual multiplicities at endpoints and interior points, then $f^{(r)}$ has a zero on $[a,b]$. Indeed, one differentiation lowers each selected multiplicity by one and Rolle's theorem gives one new zero between each pair of distinct consecutive selected zeros, so induction applies. If $\widetilde N\ge n+2$, choose any $n+2$ of these zeros counted with multiplicity; the lemma would give a zero of $Q^{(n+1)}$ on $[-1,b]$, contradicting the displayed formula. Thus $\widetilde N\le n+1$.

Since $G$ is real, each active $x_i\in(-1,1)$ gives exactly two active circle points $e^{\pm i\theta_i}$, while active $x=-1$ gives one. Hence $|E|=2r+\epsilon$. Since $\mu_i\ge2$ and $\kappa\ge1$, $|E|\le\widetilde N$. The cited active fact gives $|E|=n+1$, so

$$
n+1=|E|\le\widetilde N\le n+1.
$$

Consequently all inequalities are equalities: every $\mu_i=2$, and $\kappa=1$ if $\epsilon=1$.

For later use, interpret these multiplicities on the circle. Put $X(w):=(w+w^{-1})/2$. As a Laurent identity,

$$
1-B(w)B(w^{-1})
=1-\frac{F(w)F(w^{-1})}{M^2}
=-\frac{2^m(1-X(w))^mQ(X(w))}{M^2}.
$$

At an active $w\ne\pm1$, the factor $(1-X(w))^m$ is nonzero and $dx/dw\ne0$ at $\zeta$, so $1-B(w)B(w^{-1})$ has order $\mu_i=2$ as a Laurent function of $w$ at $\zeta$. If $-1\in E$, then $X(w)+1=(w+1)^2/(2w)$, so the $x$-multiplicity $\kappa=1$ means $1-B(w)B(w^{-1})$ has order $2$ at $w=-1$. Thus $Y(w):=w^N(1-B(w)B(w^{-1}))$ has a zero of order exactly $2$ at every active circle point and no zero at $w=1$.

Step 2: Fejer defect. Write $B^*(w)=w^NB(1/w)$, with real coefficients. Since $\deg F=N$, $F(0)=1$, and $a_n\ne0$, we have $b_0=1/M\ne0$ and $b_N=(-1)^ma_n/M\ne0$. Put

$$
Y(w):=w^N-B(w)B^*(w).
$$

Then $Y$ is a real polynomial of exact degree $2N$, with constant and leading coefficients both equal to $-b_0b_N\ne0$, and $Y(w)=w^{2N}Y(1/w)$. On $\mathbb T$,

$$
w^{-N}Y(w)=1-|B(w)|^2\ge0,
$$

not identically zero (at $w=1$ it equals $1$). Therefore every zero of $Y$ on $\mathbb T$ has even multiplicity. Off $\mathbb T$, self-reciprocity pairs each zero $\lambda$ with $1/\lambda$ with the same multiplicity. Choose one zero from each off-circle reciprocal pair, namely the one with modulus $>1$, and choose half of the multiplicity of each zero on $\mathbb T$. These choices are invariant under conjugation, so their monic product $V_0\in\mathbb R[w]$ has degree $N$. The reciprocal $V_0^*(w)=w^NV_0(1/w)$ has exactly the complementary roots. Thus $Y=C_1V_0V_0^*$ for a nonzero constant $C_1$. At any non-root point of $\mathbb T$,

$$
C_1=\frac{w^{-N}Y(w)}{w^{-N}V_0(w)V_0^*(w)}
=\frac{1-|B(w)|^2}{|V_0(w)|^2}>0.
$$

Set $V:=\sqrt{C_1}\,V_0$. Then $V\in\mathbb R[w]$, $\deg V=N$, $v_0v_N\ne0$, and

$$
B(w)B^*(w)+V(w)V^*(w)=w^N. \tag{1}
$$

If $\zeta\in\mathbb T$, then $V(\zeta)=0$ iff $Y(\zeta)=0$ iff $|B(\zeta)|=1$; hence the zero set of $V$ on $\mathbb T$ is exactly $E$. These zeros are simple. For non-real $\zeta\in E$, $Y$ has order $2$ at $\zeta$ by Step 1; if $t$ is the order of $V$ at $\zeta$, then real coefficients give order $t$ at $\overline\zeta$, while $V^*$ has order $t$ at $\zeta$ because its order there equals the order of $V$ at $\overline\zeta$. Equation (1) gives $2t=2$, hence $t=1$. At $\zeta=-1$, Step 1 gives $Y$ order $2$, and $V$ and $V^*$ have the same order at $-1$, so that order is $1$. Thus $U:=V/A$ is a real polynomial of degree $N-(n+1)=m-1$, with no zero on $\mathbb T$.

At $w=1$, $B(1)=0$, and for real $B$ also $B^*(1)=B(1)=0$. Equation (1) gives $V(1)^2=1$; since $V$ is real, $V(1)=\pm1$. In particular $A(1)\ne0$ and $U(1)\ne0$, because $1\notin E$.

Finally compare constant terms in (1). Since $B^*(0)=b_N$ and $V^*(0)=v_N$, the constant term of the left side is $b_0b_N+v_0v_N$, while $w^N$ has constant term $0$. Hence

$$
v_0v_N=-b_0b_N=-\frac{(-1)^ma_n}{M^2},
$$

so $|a_n|=M^2|v_0v_N|$. Because $A$ is monic and $A(0)=\prod_{\zeta\in E}(-\zeta)$ has modulus $1$, writing $U(w)=\sum_{j=0}^{m-1}u_jw^j$ gives $v_0=A(0)u_0$, $v_N=u_{m-1}$. Therefore

$$
|a_n|=M^2|A(0)u_0u_{m-1}|=M^2|u_0u_{m-1}|.
$$

The nonvanishing of $v_0$ and $v_N$ gives $u_0u_{m-1}\ne0$. For $m=1$, $U$ is constant and $V(1)^2=1$ gives $U(0)^2=A(1)^{-2}$, hence $|a_n|=M^2/|A(1)|^2$. This proves all assertions.

<!-- hyra:end-body -->
