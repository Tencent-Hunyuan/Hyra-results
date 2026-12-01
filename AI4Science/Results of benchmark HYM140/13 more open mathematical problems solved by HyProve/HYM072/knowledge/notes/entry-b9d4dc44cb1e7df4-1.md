# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b9d4dc44cb1e7df4)

<!-- hyra:body -->
Details on the rejected-in-general occurrence-duplication mechanism.

Let $a=\deg P_\alpha$, $b=\deg P_{\rm gap}$, $q=\deg Q_0$, with $P_\alpha,P_{\rm gap},Q_0$ explicit rational nonnegative-coefficient polynomials and $Q_0$ not zero. Given occurrence input $x$ of length $N$, form $x_\ell$ by replacing each occurrence by $\ell$ copies and thresholds by $(\ell a,\ell b)$. Add isolated source qubits so the occurrence system size is at least $\ell N$; because thresholds are multiplied by $\ell$, their bit length only grows by $O(\log\ell)$, and the fixed list encoding gives constants $c,C$ with

$$
c\ell N\le N_\ell\le C\ell N .
$$

The Hamiltonian is exactly $\ell K_x$ lifted by identities, so $g_\ell=\ell g$. F041 gives

$$
g_y\ge\frac34\alpha_\ell\ell g,\qquad
\alpha_\ell\ge\frac1{P_\alpha(N_\ell)},\qquad
N_y\ge N_\ell .
$$

Since $x$ is promised, $g\ge1/P_{\rm gap}(N)$. It suffices to arrange

$$
\ell Q_0(N_y)\ge\frac43P_{\rm gap}(N)P_\alpha(N_\ell).
$$

Using nonnegativity and the displayed length bounds, there are constants $c_0,C_0$ with

$$
\ell Q_0(N_y)\ge c_0\ell(\ell N)^q,\qquad
P_{\rm gap}(N)P_\alpha(N_\ell)\le C_0N^b(\ell N)^a .
$$

If $a\le q$, choose $\ell=K(1+N)^s$ with integer $s$ satisfying $s(q+1-a)\ge\max(0,a+b-q)$, then choose $K$ large to absorb constants. There are fixed encoding constants $C$ and a rational nonnegative coefficient polynomial

$$
P_{\alpha,\ell}(X):=P_\alpha\!\bigl(CKX(1+X)^s\bigr)
$$

such that $\alpha_\ell\ge1/P_{\alpha,\ell}(N)$. Runtime and output size are polynomial because F041's bound becomes $D(CK N(1+N)^s+P_{\rm gap}(N)+1)$. Thus occurrence duplication plus harmless unary padding does give the explicit $Q_0$ reduction under $a\le q$.

Without that condition the mechanism is not a general consequence of F041. Fix $a\ge q+1$, for example target $Q_0(X)=1+X^q$. Take $\mathcal B$ to contain one arity-one zero operator, $h=0$, $P_{\rm gap}=2$, $P_\alpha(X)=X^a$. Let $\mathcal R$ return an empty target graph on one qubit, $S=0$, $\delta=0$, $\alpha=N_\ell^{-a}$, with $D(X)=X+1$. The whole-graph F041 inequality is exact because both Hamiltonians are zero, $\delta\le\alpha g_\ell/8$, and all F041 bit/runtime hypotheses hold. Use the F041 prescription of appending isolated qubits only until the output length is at least $N_\ell$, with no further target-side amplification.

For infinitely many lengths $N$, choose a source with $\Theta(N)$ listed zero occurrences, $n=1$, and thresholds $(0,1/2)$; it is YES and has gap $1/2$. Strict occurrence duplication gives $N_\ell=\Theta(\ell N)$. The simulator output after F041's padding has $N_y=\Theta(N_\ell)$ and gap

$$
g_y=\frac{\ell}{2N_\ell^a}\le C\ell^{1-a}N^{-a}.
$$

Also $Q_0(N_y)\le C' N_y^q\le C''(\ell N)^q$, since $Q_0$ has degree $q$. Hence

$$
g_yQ_0(N_y)\le C''' \ell^{q+1-a}N^{q-a}\le C'''/N
$$

for every $\ell\ge1$, because $a\ge q+1$. For large $N$, $g_y<1/Q_0(N_y)$, so no choice of $\ell$, polynomial or otherwise, makes this pre-F041 construction target-promised. Additional target-side disjoint-copy rescaling as in F057 fixes the convention; the counterexample only rules out treating pre-F041 occurrence duplication as a universally sufficient mechanism under F041's minimal padding prescription.
<!-- hyra:end-body -->
