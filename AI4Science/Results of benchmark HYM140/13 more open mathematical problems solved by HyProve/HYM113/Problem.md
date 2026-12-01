# 113. Sample-Efficient Proper Sparse Fourier Recovery without a Tail Oracle

## Problem

For arbitrary integers $a,d\ge1$, let $G=(\mathbb Z/2^a\mathbb Z)^d$ and $N=|G|=2^{ad}$. An input is a fixed signal $X:G\to\mathbb C$, accessible only through point queries. Define

$$
\widehat X(\xi)=\frac1N\sum_{t\in G}X(t)\exp\!\left(-\frac{2\pi i\langle\xi,t\rangle}{2^a}\right),
\qquad
\sigma_k(\widehat X)_2=\min_{|\operatorname{supp}(z)|\le k}\|\widehat X-z\|_2.
$$

Given $2\le k<N$ and $0<\varepsilon\le1/2$, construct a randomized algorithm which chooses all query locations before reading any answers and returns a vector $z\in\mathbb C^G$ with at most $k$ nonzero entries such that, for every fixed input signal,

$$
\Pr\!\left[\|\widehat X-z\|_2^2\le(1+\varepsilon)\sigma_k(\widehat X)_2^2\right]\ge9/10.
$$

The running time must be bounded by a fixed polynomial in $k$, $1/\varepsilon$, and $\log N$, uniformly when $a$ and $d$ grow. The query target is a strict power improvement over cubic inverse-accuracy dependence: do there exist absolute constants $\eta\in(0,1]$ and $C\ge1$ for which the algorithm uses at most

$$
\min\!\left\{N,\ O\!\left(k\varepsilon^{-(3-\eta)}\left[\log(2N)\log(2k/\varepsilon)\right]^C\right)\right\}
$$

point queries? Both resource bounds must hold on every execution. No signal norm, tail-norm estimate, coefficient-range bound, or minimum nonzero coefficient is supplied. There is no additive error term.

Use exact complex arithmetic, exact real comparisons, square roots of nonnegative real numbers, and arithmetic on individual coordinates modulo $2^a$ at unit cost, with a primitive $2^a$-th root of unity supplied. Each random bit has unit cost, and representing or manipulating a group element charges for its $d$ coordinates. Thus the question is about exact-operation complexity, not a finite-precision implementation.

## Source

Mahdi Cheraghchi and Jingyi Lyu, *A Nonadaptive Sparse Fourier Transform in Every Dimension*, public STOC 2027 submission #520 (2026), Theorems 1-3, PDF pp. 4-5; limitations, PDF p. 7; tail estimation, PDF p. 16; computational model, PDF pp. 20-21; Sections 9-10, PDF pp. 50-60.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/520.pdf)

Idan Attias, Nader H. Bshouty, Marko Medvedev, and Nathan Srebro, *Efficient Non-Adaptive Sparse Fourier Learning on the Boolean Cube and Finite Abelian Groups*, public STOC 2027 submission #1402 (2026), PDF pp. 13 and 29.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1402.pdf)

Eric Price and David P. Woodruff, *(1+ε)-Approximate Sparse Recovery*, FOCS 2011, Section 7.
