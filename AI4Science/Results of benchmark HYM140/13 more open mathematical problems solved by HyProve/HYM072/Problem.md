# 72. A fixed unweighted two-qubit interaction with StoqMA-complete ground-energy estimation

## Problem

Does there exist a fixed real symmetric matrix $h\in\mathbb R^{4\times4}$ whose off-diagonal entries are nonpositive, for which the following promise problem is $\mathsf{StoqMA}$-complete under classical polynomial-time many-one reductions?

The matrix $h$ must be independent of both the instance and the number of qubits. Its entries must be polynomial-time computable: given an integer $t\ge1$, rational approximations with entrywise error at most $2^{-t}$ can be computed in time polynomial in $t$.

An input consists of $n$ in unary, a set

$$
E\subseteq\{(u,v):1\le u,v\le n,\ u\ne v\},
$$

and rational thresholds $a<b$, specified with polynomially many bits, with $b-a\ge1/p(n)$ for a fixed polynomial $p$. Define

$$
H_E=\sum_{(u,v)\in E}h_{uv},
$$

where $h_{uv}$ applies the first tensor factor of $h$ to qubit $u$ and the second to qubit $v$. Every ordered pair may occur at most once; $(u,v)$ and $(v,u)$ are distinct allowed pairs. All coefficients are exactly one. There are no independently supplied one-qubit terms, pinned qubits, or restrictions to a specified invariant subspace.

Promised that either $\lambda_{\min}(H_E)\le a$ or $\lambda_{\min}(H_E)\ge b$, decide which holds. The minimum is over the full $n$-qubit Hilbert space.

Here $\mathsf{StoqMA}$ is the class of promise problems verified by polynomial-size classical reversible circuits acting on an arbitrary quantum witness and computational-basis or $|+\rangle$ ancillas, followed by an $X$-basis measurement of one output qubit. For completeness and soundness thresholds $1/2\le s<c\le1$ with $c-s\ge1/\operatorname{poly}(N)$, where $N$ is the verifier's input length, a YES input has a witness accepted with probability at least $c$, while every witness for a NO input is accepted with probability at most $s$; acceptance means obtaining the $+1$ measurement outcome.

## Source

Elad Hecker, *The Complexity of Single-Interaction Hamiltonians* (2026), **§10, “Stoquasticity and pinning,” PDF p. 104**, and Definitions 31 and 33, PDF pp. 29–31, of **STOC 2027 submission #151**. The public preprint is **arXiv:2609.39592v1**; its pagination differs from the submission.

[STOC submission (PDF)](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/151.pdf#page=104) · [Public preprint, arXiv:2609.39592v1](https://arxiv.org/abs/2609.39592v1)
