# 74. Inverse-query security of Clifford–permutation–Clifford

## Problem

For $n\ge1$, let $N=2^n$. Independently sample two uniformly random **global $n$-qubit Clifford unitaries** $C_1,C_2$ and a uniformly random permutation $\pi$ of $\{0,1\}^n$. Define

$$
P_\pi|x\rangle=|\pi(x)\rangle,
\qquad U=C_1P_\pi C_2.
$$

The Clifford group consists of unitaries that conjugate Pauli operators to Pauli operators. Uniform sampling is from this finite group modulo global phase; global phases are irrelevant for the oracle access specified below.

A quantum distinguishing algorithm receives oracle access either to $(U,U^\dagger)$ or to $(V,V^\dagger)$, where $V$ is Haar-random in $\mathrm U(N)$. It may use arbitrary ancillas and oracle-independent quantum operations and make at most $t$ oracle calls in total. Each call applies the chosen unitary or its inverse to an $n$-qubit register. The direction of a call may be chosen using earlier classical outcomes. The same sampled unitary is used throughout the experiment, and the algorithm receives no descriptions of, or separate access to, $C_1,C_2,\pi$. Controlled-unitary, transpose, and complex-conjugate oracles are not supplied.

Let

$$
\Delta(n,t)=\sup_{\mathcal A}
\left|
\Pr[\mathcal A^{U,U^\dagger}=1]
-\Pr[\mathcal A^{V,V^\dagger}=1]
\right|,
$$

where the supremum is over all such $t$-query algorithms, with unrestricted computation between queries, and probabilities include both oracle sampling and the algorithm's randomness and measurements.

Is $\Delta(n,t)$ negligible in $n$ for every polynomially bounded $t$? Explicitly, is it true that for every constants $a,b>0$ there exists $n_0$ such that

$$
\Delta(n,\lfloor n^a\rfloor)\le n^{-b}
\quad\text{for every }n\ge n_0?
$$

## Source

Ben Foxman, Alex Lombardi, Fermi Ma, Barak Nehoran, and John Wright, *Quantum Lazy Sampling and Path Recording for Any Group*, **arXiv:2606.30281v2** (September 30, 2026), **§2.3, footnote 32, PDF p. 27**, and **footnote 57, PDF p. 97**.

[Submission PDF](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/483.pdf#page=27) · [arXiv](https://arxiv.org/abs/2606.30281v2)
