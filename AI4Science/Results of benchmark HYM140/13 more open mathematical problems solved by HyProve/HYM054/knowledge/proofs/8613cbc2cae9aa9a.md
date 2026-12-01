# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-8613cbc2cae9aa9a)

<!-- hyra:body -->
Let $F,D,L_k,d,\omega$ have the meanings in predecessors $65e34aa1baf8e209$, $15264306edcec71b$, and $7db9e9900291b79a$. Set

$$
\Gamma(z)=Sf(z)-zf'(z)\qquad(z\in D),\qquad
\Gamma_{\mathbb T}(\zeta)=SF(\zeta)-\zeta D(\zeta)\qquad(\zeta\in\mathbb T).
$$

Because $f(r\zeta)\to F(\zeta)$ and $f'(r\zeta)\to D(\zeta)$,

$$
\Gamma(r\zeta)=Sf(r\zeta)-r\zeta f'(r\zeta)\longrightarrow \Gamma_{\mathbb T}(\zeta).
$$

The predecessors show that $F$ and $D$ are continuous on $\mathbb T$; hence so is $\Gamma_{\mathbb T}$. Since any two branches differ by a unimodular constant, $F,D,\Gamma_{\mathbb T}$ are all multiplied by that constant when the branch changes, so the modulus of $\Gamma_{\mathbb T}$ is branch-independent. Compactness gives attainment of its boundary norm.

We prove the pointwise comparison. The predecessor representation shows $f$ has no zeros in $D$, and

$$
B(z):=\frac{zf'(z)}{f(z)}
=\sum_{k=1}^N s_k\frac{z}{z-a_k}
$$

for $z\in D$. For $z=0$, each summand is $0$. For $z\ne0$, write $u=a_k/z$; then $|u|>1$ and

$$
\frac{z}{z-a_k}=\frac1{1-u},\qquad
\frac12-\Re\frac1{1-u}
=\frac{|u|^2-1}{2|1-u|^2}\ge0.
$$

Therefore

$$
\Re B(z)\le \frac12\sum_{k=1}^Ns_k=\frac S2.
$$

Since $\Gamma(z)=f(z)(S-B(z))$ and $zf'(z)=f(z)B(z)$,

$$
|\Gamma(z)|^2-|zf'(z)|^2
=|f(z)|^2\left(|S-B(z)|^2-|B(z)|^2\right)
=2S|f(z)|^2\left(\frac S2-\Re B(z)\right)\ge0.
$$

Thus $|zf'(z)|\le|\Gamma(z)|$ throughout $D$. Fix $\zeta\in\mathbb T$ and put $z=r\zeta$, $0<r<1$. Then

$$
r|f'(r\zeta)|\le |\Gamma(r\zeta)|.
$$

Letting $r\uparrow1$ and using the radial limits above gives

$$
|D(\zeta)|\le|\Gamma_{\mathbb T}(\zeta)|.
$$

This proves the inequality at every boundary point, including unit-circle roots, without differentiating through any branch point.

It remains to identify equality at a fixed boundary point. First suppose $a_k\ne\zeta$ for all $k$. Then $F(\zeta)\ne0$, and the predecessor derivative formula gives

$$
D(\zeta)=F(\zeta)\sum_{k=1}^N\frac{s_k}{\zeta-a_k}.
$$

Put $B_\zeta=\zeta D(\zeta)/F(\zeta)=\sum_ks_k\zeta/(\zeta-a_k)$. For $a_k\ne\zeta$ and $|\zeta|=1$,

$$
\frac12-\Re\frac{\zeta}{\zeta-a_k}
=\frac{|a_k|^2-1}{2|\zeta-a_k|^2}.
$$

Hence

$$
\begin{aligned}
|\Gamma_{\mathbb T}(\zeta)|^2-|D(\zeta)|^2
&=|F(\zeta)|^2\left(|S-B_\zeta|^2-|B_\zeta|^2\right)\\
&=S|F(\zeta)|^2\sum_{k=1}^N
s_k\frac{|a_k|^2-1}{|\zeta-a_k|^2}.
\end{aligned}
$$

All terms in the last sum are nonnegative. Since $S>0$, $F(\zeta)\ne0$, and every $s_k>0$, equality holds at this non-root point if and only if $|a_k|=1$ for every $k$.

Now suppose $b\in\mathbb T$ is one of the roots. The predecessor gives $F(b)=0$. If $S_b=\sum_{a_k=b}s_k>1$, then $D(b)=0$, so $\Gamma_{\mathbb T}(b)=S\cdot0-b\cdot0=0$; equality holds with both sides zero. If $S_b=1$, then $I_b=\{j\}$, $s_j=1$, and $D(b)=\omega d H_b^*$, where $H_b^*=\prod_{k\notin I_b}\exp(s_k\Lambda_k(b))$. This number is nonzero because $\omega d\ne0$ and each exponential is nonzero. In this case

$$
\Gamma_{\mathbb T}(b)=S F(b)-bD(b)=-bD(b),
$$

so $|\Gamma_{\mathbb T}(b)|=|D(b)|$. Thus equality always holds at a boundary root, while at non-roots equality forces every root to lie on $\mathbb T$. The statement covers repeated roots and noninteger exponents $s_k>1$ because only $s_k\ge1$, $ms_k\in\mathbb N$, and the published radial formulas were used.
<!-- hyra:end-body -->
