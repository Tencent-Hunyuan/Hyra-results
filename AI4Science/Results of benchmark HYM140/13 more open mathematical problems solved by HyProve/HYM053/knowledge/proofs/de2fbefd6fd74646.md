# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-de2fbefd6fd74646)

<!-- hyra:body -->
Let

$$
\mathcal G_k:=\{G\in\mathbb C[w]:G(0)=1,\ \deg G\le k\}.
$$

Predecessor $fd079979041d7a43$ (F014) states exactly that, for every $k\ge1$, both $C_k$ and $M_k$ are attained, $C_k=M_k$, the minimizer $G_k$ for $M_k$ is unique, $G_k$ has real coefficients and $\deg G_k=k$, and the reciprocal polynomial $p_k(z)=z^kG_k(1/z)$ is the unique original minimizer $T_k^{(s)}$, with no zero at the origin. Thus all assertions before the monotonicity statement follow directly from that predecessor.

It remains to prove strict decrease. Fix integers $1\le\ell<m$. Since $\mathcal G_\ell\subseteq\mathcal G_m$, minimizing over the larger class gives

$$
M_m\le M_\ell.
$$

Suppose equality held. The polynomial $G_\ell$ belongs to $\mathcal G_\ell$, hence also to $\mathcal G_m$, and its weighted norm is $M_\ell$. Under the supposition $M_\ell=M_m$, it is therefore a minimizer for the degree-$m$ reverse problem. By uniqueness of that minimizer from predecessor $fd079979041d7a43$, it must equal $G_m$. But the same predecessor gives $\deg G_\ell=\ell$ and $\deg G_m=m$, contradicting $\ell<m$. Hence equality is impossible and $M_\ell>M_m$. Taking $\ell=m-1$ gives the asserted adjacent strict decrement for every $m\ge2$.

The proof uses no statement or proof-internal lemma from F010 or F013; its only project premise is F014, whose recursive closure is F014 and F001.
<!-- hyra:end-body -->
