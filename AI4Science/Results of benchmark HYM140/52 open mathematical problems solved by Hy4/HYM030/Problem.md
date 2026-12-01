# 30. A convex body determined by coordinate-plane X-rays but not additive

## Problem

Let $e_1,e_2,e_3$ be the standard basis of $\mathbb R^3$, and let $S=\{e_1^\perp,e_2^\perp,e_3^\perp\}$ be the three coordinate planes. For a bounded measurable set $E\subset\mathbb R^3$, define its two-dimensional X-ray parallel to $e_j^\perp$ by

$$
A_j^E(t)=\int_{e_j^\perp}\mathbf1_E(te_j+y)\,d\mathcal H^2(y),
\qquad t\in\mathbb R,
$$

where $\mathcal H^2$ measures area in the plane. These are section-area functions, not line X-rays or projection areas.

Does there exist a convex body $K\subset\mathbb R^3$, meaning a compact convex set with nonempty interior, with both of the following properties?

1. **Uniqueness among measurable sets:** every bounded measurable $E\subset\mathbb R^3$ with $A_j^E=A_j^K$ almost everywhere on $\mathbb R$, for $j=1,2,3$, satisfies $\operatorname{vol}_3(E\mathbin\triangle K)=0$.
2. **Failure of $S$-additivity:** there are no measurable functions $h_1,h_2,h_3:\mathbb R\to\mathbb R$, bounded on compact sets, for which $K$ agrees up to a set of volume zero with either

$$
\{(x_1,x_2,x_3):h_1(x_1)+h_2(x_2)+h_3(x_3)>0\}
$$

or the same set with $>0$ replaced by $\ge0$.

## Source

Richard J. Gardner, *Geometric Tomography*, **second edition**, Encyclopedia of Mathematics and its Applications **58**, Cambridge University Press, **2006**, Chapter 2, **Problem 2.9, p. 87**: “Is there a convex body with the properties of the polyhedron $P$ of Theorem 2.3.24?” Theorem 2.3.24, pp. 82–84, specifies uniqueness from the two-dimensional coordinate-plane X-rays together with failure of $S$-additivity. See also Definition 2.3.9, p. 74, and the boundedness convention in §2.3, p. 69. ISBN: **978-0-521-86680-4**.

[Publisher's book page](https://www.cambridge.org/9780521866804)
