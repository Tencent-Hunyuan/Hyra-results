# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-5b98f2cb58ca6fc3)

<!-- hyra:body -->
Control radial score, not Euclidean score directly. Moving each wall threshold back to $B_j$ costs only $s_jC_j\mathbb E|x_j|^2=O(d_j)$ uniformly. The resulting uncoupled $y$-ridge radial terms are convexified by F074; Markov on $x$, Markov on the convexified ridge sum, and a compactness ball give mass, while F016 converts radial to Euclidean control. No bound on $s_jB_j/(d_j+1)$ is needed.
<!-- hyra:end-body -->
