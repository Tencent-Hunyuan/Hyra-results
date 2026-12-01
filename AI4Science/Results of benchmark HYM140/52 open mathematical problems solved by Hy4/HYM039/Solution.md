# HYM039 · A locally free symplectic circle action with both contractible and noncontractible orbits

*HY4*

## Problem

Does there exist a smooth symplectic, non-Hamiltonian, locally free action of $S^1$ on a closed connected symplectic manifold $(M,\omega)$ such that some, but not all, of its orbits are contractible?

Here closed means compact without boundary, symplectic means that the action preserves $\omega$, and locally free means that every stabilizer is finite. Finite nontrivial stabilizers are allowed, but fixed points are not. For the infinitesimal generator $X$, non-Hamiltonian means that $\iota_X\omega$ is not exact.

An orbit is contractible if its inclusion into $M$ is null-homotopic. The required action must therefore have two orbits $\mathcal O_1,\mathcal O_2$ such that

$$
\mathcal O_1\hookrightarrow M\text{ is null-homotopic},\qquad
\mathcal O_2\hookrightarrow M\text{ is not null-homotopic}.
$$

These are conditions on orbit inclusions, not merely on the parametrized maps $S^1\to M$, which can cover an orbit more than once.

## Solution

**Answer: Yes.** In fact, the construction gives examples in every even dimension at least $8$.

### External input

We use the following theorem.

> **Theorem (Kotschick [K, Theorem 2]).** In every even dimension $\ge 6$ there exists a closed symplectic manifold $(N,\omega_N)$ with a symplectic free $S^1$-action whose orbits are contractible.

Kotschick’s $6$-dimensional example is constructed as a principal circle bundle over the mapping torus of a diffeomorphism of a connected K3 surface, hence is connected. Alternatively, if one reads the theorem as not explicitly asserting connectedness, one may take a connected component: $S^1$ is connected, so it preserves each component, and a nullhomotopy of a loop lying in one component has image in that component. We apply the theorem with $\dim N=6$. Since the action is free, the parametrized orbit map $S^1\to N$ is the orbit inclusion up to the tautological diffeomorphism, so “orbits are contractible” has exactly the same meaning as in the problem.

For context, the question is recorded as Question 8.2 in Henigman–Karshon [HK], where negative answers for free actions and in dimension four are noted. The example below answers the existence question affirmatively.

### A preliminary observation about orbit inclusions

Let $S^1=\mathbb R/\mathbb Z$, and write $t\cdot x$ for the action. For any two points $x,y$ in a connected $S^1$-manifold, the parametrized orbit maps

$$
p_x(t)=t\cdot x,\qquad p_y(t)=t\cdot y
$$

are homotopic: if $\gamma$ is a path from $x$ to $y$, then $F(s,t)=t\cdot\gamma(s)$ gives a free homotopy.

If $x$ has stabilizer $\mathbb Z_k\subset S^1$, then $p_x$ is the $k$-fold covering of the actual orbit inclusion $\mathcal O_x\hookrightarrow M$. Thus the difference in the problem can only arise from torsion: the parametrized orbits may all be nullhomotopic while an exceptional orbit inclusion represents a nontrivial $k$-torsion loop. The construction below realizes precisely this phenomenon.

### Construction

Choose Kotschick’s connected $6$-dimensional example $(N,\omega_N)$ with free symplectic $S^1$-action and contractible orbits. Let $(\Sigma,\omega_\Sigma)=(S^2,\omega_{\mathrm{std}})$, and let

$$
\rho:S^2\to S^2,\qquad \rho(x,y,z)=(-x,-y,z),
$$

be the half-turn about the $z$-axis. It preserves $\omega_{\mathrm{std}}$, and its fixed set consists of the two poles

$$
z_+=(0,0,1),\qquad z_-=(0,0,-1).
$$

Set

$$
E:=N\times S^2,\qquad \widetilde\omega:=\pi_N^*\omega_N+\pi_\Sigma^*\omega_{\mathrm{std}},
$$

with $S^1$-action

$$
t\cdot(n,z):=(t\cdot n,z).
$$

Let $\tau:E\to E$ be

$$
\tau(n,z):=\left(\frac12\cdot n,\rho(z)\right).
$$

Then $\tau^2=\mathrm{id}$. It is free because $\tau(n,z)=(n,z)$ would imply $\frac12\cdot n=n$, contradicting freeness of the action on $N$. It commutes with the $S^1$-action because $S^1$ is abelian and the $S^1$-action acts trivially on the second factor. It also preserves $\widetilde\omega$, since both factors do.

Let

$$
M:=E/\langle\tau\rangle,\qquad q:E\to M
$$

be the quotient. Since $\langle\tau\rangle\cong\mathbb Z_2$ acts freely and properly by diffeomorphisms, $M$ is a closed connected smooth $8$-manifold and $q$ is a twofold covering. Because $\tau^*\widetilde\omega=\widetilde\omega$, there is a unique symplectic form $\omega$ on $M$ with

$$
q^*\omega=\widetilde\omega.
$$

Because the $S^1$-action commutes with $\tau$, it descends to an action on $M$:

$$
t\cdot[n,z]:=[t\cdot n,z].
$$

This action preserves $\omega$, since pulling back by $q$ reduces to the invariance of $\widetilde\omega$.

### Stabilizers

Fix $(n,z)\in E$. In the quotient,

$$
t\cdot[n,z]=[n,z]
$$

holds exactly when

$$
(t\cdot n,z)=(n,z)\quad\text{or}\quad (t\cdot n,z)=\tau(n,z)=\left(\frac12\cdot n,\rho(z)\right).
$$

If $z$ is not a pole, then $\rho(z)\ne z$, and freeness on $N$ gives only $t=0$. Thus points over non-poles have trivial stabilizer.

If $z=z_\pm$, then $\rho(z)=z$, and the second possibility gives $t=\frac12$, while the first gives $t=0$. Thus points over the two poles have stabilizer

$$
\left\{0,\frac12\right\}\cong\mathbb Z_2.
$$

In particular the descended action is locally free and has no fixed points.

### A contractible orbit

Choose $z_0\in S^2\setminus\{z_+,z_-\}$ and $n_0\in N$. The orbit

$$
\mathcal O_0:=S^1\cdot[n_0,z_0]
$$

has trivial stabilizer, so

$$
\gamma_0:S^1=\mathbb R/\mathbb Z\to M,\qquad
\gamma_0(t):=[t\cdot n_0,z_0],
$$

parametrizes the inclusion $\mathcal O_0\hookrightarrow M$.

Its lift to $E$ is

$$
\widetilde\gamma_0(t)=(t\cdot n_0,z_0).
$$

By Kotschick’s theorem, $t\mapsto t\cdot n_0$ is nullhomotopic in $N$; equivalently it extends to a map $F:D^2\to N$. Then $x\mapsto q(F(x),z_0)$ extends $\gamma_0$ to $D^2$. Therefore the orbit inclusion $\mathcal O_0\hookrightarrow M$ is nullhomotopic.

### A noncontractible orbit

Now choose the north pole $z_+$. The orbit

$$
\mathcal O_+:=S^1\cdot[n_0,z_+]
$$

has stabilizer $\{0,\frac12\}$, so the inclusion $\mathcal O_+\hookrightarrow M$ is represented by

$$
\gamma_+:S^1=\mathbb R/\mathbb Z\to M,\qquad
\gamma_+(s):=\left[\frac{s}{2}\cdot n_0,z_+\right].
$$

Indeed this map is a diffeomorphism onto $\mathcal O_+$.

Let

$$
\widetilde\gamma_+:[0,1]\to E,\qquad
\widetilde\gamma_+(s):=\left(\frac{s}{2}\cdot n_0,z_+\right).
$$

Then $q\circ\widetilde\gamma_+=\gamma_+$, and

$$
\widetilde\gamma_+(0)=(n_0,z_+),\qquad
\widetilde\gamma_+(1)=\left(\frac12\cdot n_0,z_+\right)=\tau(n_0,z_+).
$$

Since $\tau(n_0,z_+)\ne(n_0,z_+)$, the lift of $\gamma_+$ starting at $(n_0,z_+)$ does not close.

Suppose $\gamma_+$ were nullhomotopic. Then $\gamma_+$ would extend to a map $G:D^2\to M$. Since $D^2$ is simply connected, $G$ lifts to a map $\widetilde G:D^2\to E$ with $\widetilde G(1,0)=(n_0,z_+)$. On the boundary $e^{2\pi i s}$, uniqueness of path lifting gives $\widetilde G(e^{2\pi i s})=\widetilde\gamma_+(s)$ for $0\le s\le1$. But $e^{2\pi i0}=e^{2\pi i1}$, so continuity would force

$$
(n_0,z_+)=\widetilde\gamma_+(0)=\widetilde\gamma_+(1)=\tau(n_0,z_+),
$$

contradicting freeness of $\tau$. Hence $\gamma_+$ is not nullhomotopic, and so the orbit inclusion

$$
\mathcal O_+\hookrightarrow M
$$

is not nullhomotopic.

Notice the point emphasized in the question: the parametrized orbit map at the pole is

$$
t\longmapsto[t\cdot n_0,z_+]=\gamma_+(2t),
$$

the double cover of $\gamma_+$; it is nullhomotopic, because its lift $t\mapsto(t\cdot n_0,z_+)$ is nullhomotopic in $E$. The orbit inclusion $\gamma_+$ itself is not.

### Non-Hamiltonianity

The descended action has no fixed points, by the stabilizer computation. If it were Hamiltonian, say

$$
\iota_X\omega=dH
$$

for its infinitesimal generator $X$, then $H$ would attain a maximum and a minimum on the compact manifold $M$. At such a point $p$, $dH_p=0$, hence $\omega_p(X_p,\cdot)=0$, and nondegeneracy of $\omega$ gives $X_p=0$. Thus $p$ would be a fixed point, contradiction. Therefore $\iota_X\omega$ is not exact.

### Conclusion

The closed connected symplectic manifold $(M,\omega)$ constructed above carries a smooth symplectic locally free $S^1$-action with no fixed points, hence non-Hamiltonian. The orbit over any non-pole of $S^2$ has trivial stabilizer and is contractible; the orbit over either pole has stabilizer $\mathbb Z_2$ and is not contractible. Thus some but not all orbits are contractible.

Using Kotschick’s examples in any even dimension $2m\ge6$ instead of $N^6$ gives the same construction in dimension $2m+2$, so examples exist in every even dimension at least $8$.

### References

- [K] D. Kotschick, *Free circle actions with contractible orbits on symplectic manifolds*, Math. Z. **252** (2006), no. 1, 19–25. arXiv:math/0410243.
- [HK] R. Henigman and Y. Karshon, *Symplectic torus actions with non-contractible orbits*, arXiv:2607.21159 (2026), Question 8.2.

## Source

Rei Henigman and Yael Karshon, *Symplectic torus actions with non-contractible orbits*, **arXiv:2607.21159v1**, §8.1, **Question 8.2, p. 27**. The orbit-contractibility convention is stated on p. 3.

[Question 8.2 (PDF, p. 27)](https://arxiv.org/pdf/2607.21159v1#page=27) · [Orbit convention (PDF, p. 3)](https://arxiv.org/pdf/2607.21159v1#page=3) · [arXiv:2607.21159v1](https://arxiv.org/abs/2607.21159v1)
