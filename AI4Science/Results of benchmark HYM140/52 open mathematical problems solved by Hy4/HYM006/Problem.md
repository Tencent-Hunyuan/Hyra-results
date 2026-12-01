# 6. Equivalence of binary quadratic forms over real quadratic fields

## Problem

Let $K=\mathbb Q(\sqrt D)$, where $D>1$ is a squarefree integer, and let $\mathcal O_K$ be its ring of integers. Write $\gamma'$ for the conjugate of $\gamma\in K$.

An element of $\mathcal O_K$ is totally positive if it is positive under both real embeddings of $K$. A totally positive element is additively indecomposable if it cannot be written as a sum of two totally positive elements of $\mathcal O_K$. Two elements are associated if they differ by multiplication by a unit of $\mathcal O_K$.

Choose totally positive, additively indecomposable elements $\alpha,\beta\in\mathcal O_K$. Assume that $\beta$ is associated with neither $\alpha$ nor $\alpha'$, and that, for every $\eta\in\mathcal O_K$,

$$
\beta\notin\{\alpha\eta^2,\alpha'\eta^2\},\qquad
\alpha\notin\{\beta\eta^2,\beta'\eta^2\}.
$$

For rational integers $m,n$, define

$$
Q_1(x,y)=\alpha x^2+2mxy+\alpha'y^2,\qquad
Q_2(x,y)=\beta x^2+2nxy+\beta'y^2,
$$

and assume that both forms are positive definite under each real embedding of $K$.

Can such forms ever be equivalent over $\mathcal O_K$? Equivalently, can there exist a matrix

$$
U=\begin{pmatrix}u&v\\w&z\end{pmatrix}\in\mathrm{GL}_2(\mathcal O_K)
$$

such that $Q_1(x,y)=Q_2(ux+vy,wx+zy)$ identically?

## Source

Magdaléna Tinková and Pavlo Yatsyna, *Additively indecomposable quadratic forms over totally real number fields*, **arXiv:2502.05991v2**, §5.2, the unnumbered Question after Lemma 5.12 and before Proposition 5.13.

[arXiv:2502.05991v2](https://arxiv.org/abs/2502.05991v2)
