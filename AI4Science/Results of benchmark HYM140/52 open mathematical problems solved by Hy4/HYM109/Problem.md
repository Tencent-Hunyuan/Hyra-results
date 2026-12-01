# 109. Sartayev's speciality conjecture for transposed Poisson algebras

## Problem

Let $\Bbbk$ be a field of characteristic zero. A transposed Poisson algebra is a $\Bbbk$-vector space $A$ with a commutative associative bilinear product $\cdot$ and a Lie bracket $[\ ,\ ]$ satisfying

$$
2z\cdot[x,y]=[z\cdot x,y]+[x,z\cdot y]
\qquad(x,y,z\in A).
$$

The product need not have an identity, and $A$ need not be finite-dimensional.

Must there exist a Poisson $\Bbbk$-algebra $P$, a linear map $D:P\to P$ that is a derivation of both its products, and an injective $\Bbbk$-linear map $\iota:A\to P$ satisfying

$$
\iota(x\cdot y)=\iota(x)D(\iota(y)),\qquad
\iota([x,y])=\{\iota(x),\iota(y)\}
\qquad(x,y\in A)?
$$

Here the juxtaposition product on $P$ is commutative and associative, and its Lie bracket $\{\ ,\ \}$ obeys the Poisson identity

$$
\{u,vw\}=\{u,v\}w+v\{u,w\}.
$$

The two derivation requirements are

$$
D(uv)=D(u)v+uD(v),\qquad
D\{u,v\}=\{D(u),v\}+\{u,D(v)\}.
$$

Equivalently, is every transposed Poisson algebra special when viewed as a Gelfand–Dorfman algebra with Novikov product $x\circ y=x\cdot y$, where the target product is $u\circ v=uD(v)$? The ambient algebra $P$ may be infinite-dimensional even when $A$ is finite-dimensional.

## Source

Bauyrzhan Sartayev, *Some generalizations of the variety of transposed Poisson algebras*, **arXiv:2305.12869v6**, **Conjecture 4.3**; published in **Communications in Mathematics (2024)**. The Introduction defines speciality by embedding into a differential Poisson algebra with the operations $x\circ y\mapsto xD(y)$ and $[x,y]\mapsto\{x,y\}$. It is this **Gelfand–Dorfman notion of speciality** that is used here.

[Conjecture 4.3](https://arxiv.org/html/2305.12869v6#S4.Thmtheorem3) · [arXiv:2305.12869v6](https://arxiv.org/abs/2305.12869v6)
