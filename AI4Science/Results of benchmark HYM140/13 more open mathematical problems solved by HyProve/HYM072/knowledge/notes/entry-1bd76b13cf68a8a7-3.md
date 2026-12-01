# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1bd76b13cf68a8a7)

<!-- hyra:body -->
Decision: keep S as credible but do not spend further effort on exact first-order sums or norm-approximation arguments. The published proof uses the Pauli Fourier coefficient at $Z_uZ_vZ_c$: any two-local operator has zero there, while $\eta g_S$ has coefficient $-\eta$, and trace/operator norm duality gives the lower bound. This neat invariant should be checked before proposing any full-Hilbert gadget.

Remaining possibilities: perturbation theory with high-energy states outside a selected code; gadget whose graph depends on the selector value but does not preserve the full Hilbert; mediator chosen adaptively from graph data—not allowed since selector qubits are quantum inputs in Hecker's three-local occurrence, so a two-local replacement must work for both c=0 and c=1 branches unless the surrounding reduction never uses selector superposition. Hecker uses selector qubits as fresh classical controls counted by input graph, so one might instead map each triple directly to an occurrence gadget depending on whether the edge was selected; that is closer to Route A/D than to simulating $g_S$ on a free selector.

No worker restart is implied by this route update; if a worker is running, changed formal routes take effect when it next reads input hashes.
<!-- hyra:end-body -->
