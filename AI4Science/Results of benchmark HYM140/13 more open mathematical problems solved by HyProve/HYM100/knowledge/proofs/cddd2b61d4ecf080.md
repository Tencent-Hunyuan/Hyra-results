# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-cddd2b61d4ecf080)

<!-- hyra:body -->
By the predecessor fact $b292b18d6b332c5a$, for each of the two presentations the canonical data are well defined: $B$ is the finite nonempty set of additive atoms of $A$, $\gcd(B)=1$, $\Theta_B\subseteq\sigma\subseteq\operatorname{Eq}_B$, and $P_a/\sim$ is isomorphic to $P_B/\sigma$; similarly $C,\tau$ give a canonical presentation of $P_c/\rho$. We may therefore replace both semigroups by their canonical presentations and write

$$
S=P_B/\sigma,\qquad T=P_C/\tau,
$$

where $B$ is the atom set of $A=\{\sum_{b\in B}b u_b:u\in P_B\}$ and $C$ is the atom set of $D=\{\sum_{c\in C}c v_c:v\in P_C\}$. Both $A$ and $D$ have gcd $1$. Let

$$
\partial_S([u]_\sigma)=\sum_{b\in B}b u_b,\qquad
\partial_T([v]_\tau)=\sum_{c\in C}c v_c
$$

be the two degree maps.

First let $f:S\to T$ be any semigroup homomorphism. For each $b\in B$, choose $m_b\in P_C$ with $f([e_b]_\sigma)=[m_b]_\tau$, and set $E_b=\partial_T([m_b]_\tau)>0$. If $b,b'\in B$, then the pure-fibre relation

$$
b'e_b\ \sigma\ b e_{b'}
$$

holds because both vectors have $B$-degree $bb'$, which is a positive multiple of $b$ and of $b'$ and hence lies in $H_B$. Applying $f$ gives

$$
b' m_b\ \tau\ b m_{b'}.
$$

Since $\tau\subseteq\operatorname{Eq}_C$, degrees give

$$
b'E_b=bE_{b'}.
$$

Thus $E_b/b$ is a common positive rational number. Write it in lowest terms. Its denominator divides every $b\in B$; because $\gcd(B)=1$, the denominator is $1$. Hence there is $r\in\mathbb Z_{>0}$ such that $E_b=rb$ for all $b\in B$. For arbitrary $u=\sum_bu_be_b\in P_B$,

$$
\partial_T(f([u]_\sigma))
=\sum_{b\in B}u_bE_b
=r\sum_{b\in B}bu_b
=r\,\partial_S([u]_\sigma).
$$

So every homomorphism has a degree multiplier $r$.

Now suppose $f$ is an isomorphism. Since $f$ is onto,

$$
D=\partial_T(T)=\partial_T(f(S))=rA.
$$

Both $A$ and $D$ have gcd $1$, while $\gcd(rA)=r$; hence $r=1$. Therefore $A=D$, and by the definition of the atom set $B=C$. We identify the two copies of $P_B$.

For each $b\in B$, the degree-$b$ fibre in $P_C/\tau=P_B/\tau$ is a singleton. Indeed, if $v\in P_B$ has $\sum_{c\in B}c v_c=b$, then $\sum_c v_c=1$: if this sum were at least $2$, write $v=p+q$ with $p,q\in P_B$, giving $b=\partial_S(p)+\partial_S(q)$ with both degrees in $A$, contradicting $b\in B$. Hence $v=e_b$. Since $r=1$, $f([e_b]_\sigma)$ has degree $b$, so

$$
f([e_b]_\sigma)=[e_b]_\tau.
$$

The canonical generators generate the nonunital semigroup $P_B/\sigma$, so for every $u\in P_B$,

$$
f([u]_\sigma)=[u]_\tau.
$$

If $u\ \sigma\ v$, then $[u]_\sigma=[v]_\sigma$, and applying $f$ gives $[u]_\tau=[v]_\tau$; hence $u\ \tau\ v$. Thus $\sigma\subseteq\tau$. Conversely, if $u\ \tau\ v$, then the displayed formula and injectivity of $f$ give $[u]_\sigma=[v]_\sigma$, so $u\ \sigma\ v$. Therefore $\sigma=\tau$. This proves necessity.

Conversely, assume $A=D$ and $\sigma=\tau$ after the forced identification $B=C$. The predecessor supplies isomorphisms

$$
P_a/\sim\ \cong\ P_B/\sigma,\qquad P_c/\rho\ \cong\ P_C/\tau.
$$

Since $B=C$ and $\sigma=\tau$, the middle two quotients are literally the same semigroup under the identity map on $P_B$. Composing the predecessor isomorphisms gives an isomorphism $P_a/\sim\to P_c/\rho$.

Necessity also showed that any isomorphism between the canonical quotients fixes every canonical generator $[e_b]$. Since these generate, the isomorphism is unique. In particular the induced isomorphism between the original presentations is unique after composing with the predecessor normalizations, and every automorphism of such a semigroup is the identity.

Finally, the bijection statement follows. Given a pair $(B,\sigma)$ satisfying the stated three conditions, the presentation $P_B/\sigma$ satisfies the F005 sandwich hypotheses and its canonical construction applied to the identity indexing returns the same pair. The preceding necessity and sufficiency show that two such pairs produce isomorphic semigroups exactly when they are equal as pairs.
<!-- hyra:end-body -->
