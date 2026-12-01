# HYM090 · Volume-normalized Dirichlet eigenvalue monotonicity on spherical and hyperbolic balls

*HY4*

## Problem

Let $n\ge2$. For $\Theta<0$, let $C(\Theta)$ be the geodesic ball of radius $|\Theta|$ in hyperbolic $n$-space of sectional curvature $-1$. For $0<\Theta<\pi$, let $C(\Theta)$ be the spherical cap of geodesic radius $\Theta$ in the unit $n$-sphere.

Write $V(\Theta)=|C(\Theta)|$ for its Riemannian volume. Let $\lambda_k(\Theta)$ be the $k$-th Dirichlet eigenvalue, counted with multiplicity in nondecreasing order, of

$$
-\Delta_{C(\Theta)}u=\lambda u,\qquad u|_{\partial C(\Theta)}=0,
$$

where $\Delta_{C(\Theta)}$ is the Laplace–Beltrami operator. Define

$$
F_k(\Theta)=\lambda_k(\Theta)V(\Theta)^{2/n}\qquad(\Theta\ne0),
$$

and continue it at zero by its Euclidean limit

$$
F_k(0)=\lambda_k(B^n)|B^n|^{2/n},
$$

where $B^n$ is the Euclidean unit ball and $\lambda_k(B^n)$ its $k$-th Dirichlet eigenvalue.

Prove or disprove that $F_k$ is strictly decreasing on $(-\infty,\pi)$ for every integer $k\ge2$ and every $n\ge2$; that is,

$$
\Theta_1<\Theta_2\quad\Longrightarrow\quad F_k(\Theta_1)>F_k(\Theta_2).
$$

## Solution

The assertion is disproved already in dimension $n=2$, with $k=5$. The key observation is that for this $n,k$,

$$
F_5(\pi/2)=\lim_{\Theta\uparrow\pi}F_5(\Theta),
$$

which is incompatible with strict decrease on $(\pi/2,\pi)$.

Literature context: Langford and Laugesen proved related monotonicities for $\sin^2\Theta/\sinh^2|\Theta|$ normalization in dimension $2$ and for low eigenvalues under radius normalization; Harman later extended the $\sin^2$-type theorem to $n\ge3$ and stated the volume-normalized statement considered here as Conjecture 1.5. The endpoint argument below gives a counterexample. See the references at the end.

### 1. Two standard facts in a form needed here

We shall use the classical spherical-harmonic theorem on the unit round two-sphere:

> On $S^2$, the eigenvalues of $-\Delta$ are
>
> $$
> \ell(\ell+1),\qquad \ell=0,1,2,\dots,
> $$
>
> with multiplicity $2\ell+1$. The eigenspace for $\ell$ is the restriction to $S^2$ of the homogeneous harmonic polynomials of degree $\ell$ in $\mathbb R^3$.

This is the $n=2$ case of the standard computation of the spectrum of round spheres; see for example I. Chavel, *Eigenvalues in Riemannian Geometry*, 2nd ed., Academic Press, 1984, Chapter II. Its hypotheses are satisfied here: $S^2$ is compact, smooth, and equipped with the unit round metric.

We also need the following elementary consequence of the zero $H^1$-capacity of a point in a surface.

#### Lemma
Let $p\in S^2$ and $\Omega=S^2\setminus\{p\}$. Then $H_0^1(\Omega)=H^1(S^2)$. Consequently the Dirichlet spectrum of $\Omega$ equals the spectrum of $S^2$.

**Proof.** It suffices to prove $C_c^\infty(\Omega)$ is dense in $H^1(S^2)$, since smooth functions are dense in $H^1(S^2)$. Let $v\in C^\infty(S^2)$. In a geodesic polar coordinate $r=d(x,p)$, choose $\delta=\sqrt\varepsilon$ and define

$$
\eta_\varepsilon(r)=
\begin{cases}
0,&0<r\le\varepsilon,\\[2mm]
\dfrac{\log(r/\varepsilon)}{\log(\delta/\varepsilon)},&\varepsilon<r<\delta,\\[2mm]
1,&r\ge\delta .
\end{cases}
$$

Then $\eta_\varepsilon v\in C_c(S^2\setminus\{p\})$, after smoothing the two corners if desired. Put $L_\varepsilon=\log(\delta/\varepsilon)=\frac12\log(1/\varepsilon)$. Since $0\le 1-\eta_\varepsilon\le1$ and $\operatorname{supp}(1-\eta_\varepsilon)\subset B(p,\delta)$, the $L^2$-norms of $(1-\eta_\varepsilon)v$ and $(1-\eta_\varepsilon)\nabla v$ tend to $0$. Also

$$
\int_{B_\delta\setminus B_\varepsilon} |v|^2|\nabla\eta_\varepsilon|^2\,dA
\le C\|v\|_\infty^2\frac1{L_\varepsilon^2}
   \int_\varepsilon^\delta \frac{dr}{r}
= \frac{C\|v\|_\infty^2}{L_\varepsilon}\to0 .
$$

Thus $\eta_\varepsilon v\to v$ in $H^1$. Approximating a general $H^1$-function first by a smooth $v$ proves the density. Hence $H_0^1(\Omega)=H^1(S^2)$. The spectral statement follows because the Dirichlet form is the same. $\square$

We next record the standard convergence of Dirichlet eigenvalues for the increasing family $C(\Theta)$ as $\Theta\uparrow\pi$. Let

$$
\Omega_\Theta=C(\Theta),\qquad \Omega=S^2\setminus\{p\},
$$

where $p$ is the south pole. Then $\bigcup_{\Theta<\pi}\Omega_\Theta=\Omega$. Since $H_0^1(\Omega_\Theta)\subset H_0^1(\Omega)=H^1(S^2)$, domain monotonicity gives

$$
\lambda_j(\Omega_\Theta)\ge \lambda_j(S^2).
$$

For the reverse inequality, fix $j$ and $\varepsilon>0$. Choose a $j$-dimensional subspace $E\subset C_c^\infty(\Omega)$ whose Rayleigh quotients are at most $\lambda_j(S^2)+\varepsilon$; this is possible by the density just proved and the min-max principle. Since $E$ is finite-dimensional and its basis functions have compact support in $\Omega$, there exists $\Theta_0<\pi$ such that $E\subset H_0^1(\Omega_\Theta)$ for every $\Theta\ge\Theta_0$. Therefore

$$
\lambda_j(\Omega_\Theta)\le \lambda_j(S^2)+\varepsilon
\quad(\Theta\ge\Theta_0).
$$

Letting $\varepsilon\downarrow0$ gives

$$
\lim_{\Theta\uparrow\pi}\lambda_j(\Omega_\Theta)=\lambda_j(S^2).
\tag{1}
$$

### 2. The value at the hemisphere

Let $H=C(\pi/2)$, the open northern hemisphere, with Dirichlet boundary on the equator $z=0$. Reflection in the equator shows that the Dirichlet spectrum of $H$ consists exactly of the restrictions to $H$ of spherical harmonics that are odd under $(x,y,z)\mapsto(x,y,-z)$. Indeed, a Dirichlet eigenfunction on $H$ extends oddly to an eigenfunction on $S^2$; conversely, every odd spherical harmonic restricts to a Dirichlet eigenfunction on $H$.

Using homogeneous harmonic polynomials, the first relevant odd spaces are:

- degree $1$, eigenvalue $2$: spanned by $z$; dimension $1$;
- degree $2$, eigenvalue $6$: spanned by $xz,yz$; dimension $2$;
- degree $3$, eigenvalue $12$: spanned by

  $$
  z(5z^2-3(x^2+y^2+z^2)),\quad z(x^2-y^2),\quad xyz;
  $$

  dimension $3$.

The degree $0$ harmonic is even and gives no Dirichlet eigenvalue. Since the full-sphere eigenvalues increase as $0,2,6,12,\ldots$, the first six Dirichlet eigenvalues of $H$ are therefore

$$
2;\quad 6,6;\quad 12,12,12 .
$$

Thus

$$
\lambda_5(H)=12.
$$

For $n=2$,

$$
V(\Theta)=2\pi(1-\cos\Theta),
$$

so $V(\pi/2)=2\pi$. Hence

$$
F_5(\pi/2)=\lambda_5(H)V(\pi/2)=12\cdot2\pi=24\pi.
\tag{2}
$$

### 3. The limiting value as the cap fills the sphere

From the spherical-harmonic theorem, the first eigenvalues of $S^2$ are

$$
0\quad(1\text{ time}),\qquad
2\quad(3\text{ times}),\qquad
6\quad(5\text{ times}).
$$

Therefore

$$
\lambda_5(S^2)=6.
$$

By (1),

$$
\lim_{\Theta\uparrow\pi}\lambda_5(C(\Theta))=6.
$$

Also $V(\Theta)=2\pi(1-\cos\Theta)\to4\pi=|S^2|$. Consequently

$$
\lim_{\Theta\uparrow\pi}F_5(\Theta)
=
\lim_{\Theta\uparrow\pi}\lambda_5(C(\Theta))V(\Theta)
=
6\cdot4\pi
=
24\pi.
\tag{3}
$$

Equations (2) and (3) give

$$
F_5(\pi/2)=\lim_{\Theta\uparrow\pi}F_5(\Theta)=24\pi.
\tag{4}
$$

### 4. Contradiction with strict decrease

Let $b=3\pi/4\in(\pi/2,\pi)$. There are two possibilities.

If $F_5(b)\ge F_5(\pi/2)$, then with $\Theta_1=\pi/2<\Theta_2=b$ the claimed implication already fails, because it would require $F_5(\pi/2)>F_5(b)$.

If $F_5(b)<F_5(\pi/2)$, then by (4) we may choose $\Theta_2\in(b,\pi)$ sufficiently close to $\pi$ such that

$$
F_5(\Theta_2)>F_5(b).
$$

Then $\Theta_1=b<\Theta_2$, while the desired conclusion $F_5(\Theta_1)>F_5(\Theta_2)$ is false.

Thus in either case there exist $\Theta_1<\Theta_2<\pi$ for which $F_5(\Theta_1)\le F_5(\Theta_2)$. Hence the proposed strict decrease is false for $n=2$ and $k=5$, and a fortiori the universal statement over all $n\ge2$ and $k\ge2$ is false.

### References

- I. Chavel, *Eigenvalues in Riemannian Geometry*, 2nd ed., Pure and Applied Mathematics 115, Academic Press, Orlando, 1984. (Classical spectrum of round spheres.)
- J. J. Langford and R. S. Laugesen, “Scaling inequalities for spherical and hyperbolic eigenvalues,” *Journal of Spectral Theory* 13 (2023), no. 1, 263–296. DOI: 10.4171/JST/447. (Related $\sin^2$- and radius-normalization monotonicities.)
- S. Harman, “Scaling inequalities and limits for Robin and Dirichlet eigenvalues,” arXiv:2409.03050 (2024). (Higher-dimensional $\sin^2$-normalization theorem and the volume-normalized Dirichlet conjecture.)

## Source

Scott Harman, *Scaling inequalities and limits for Robin and Dirichlet eigenvalues*, **Journal of Mathematical Analysis and Applications 544 (2025), 129082**, **Conjecture 1.5, “Dirichlet monotonicity with volume scaling,” journal PDF p. 7**.

[Conjecture 1.5 (journal PDF, p. 7)](https://par.nsf.gov/servlets/purl/10569469#page=7) · [Journal article](https://doi.org/10.1016/j.jmaa.2024.129082)
