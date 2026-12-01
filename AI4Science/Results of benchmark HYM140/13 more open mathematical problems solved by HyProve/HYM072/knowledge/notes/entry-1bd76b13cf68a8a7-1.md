# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1bd76b13cf68a8a7)

<!-- hyra:body -->
This route preserves Hecker's three-local architecture and asks only for one locality reduction. Required interface: graph gadget F_h on ports u,v,c, with no pinning, whose ground block as a function of c approximates gS; selector c must remain an instance qubit with graph-degree freedom only. The output problem already permits fresh selector occurrence triples, so a constant-size replacement would immediately make Stoq-SIH2 complete. If gadget has several free ancillas, duplicate them per occurrence to preserve distinctness. Pitfalls: effective Hamiltonian must be valid for c superposition; a blockwise statement only after measurement is insufficient unless the exact Hamiltonian is block diagonal in c to required precision; no parallel edges.
<!-- hyra:end-body -->
