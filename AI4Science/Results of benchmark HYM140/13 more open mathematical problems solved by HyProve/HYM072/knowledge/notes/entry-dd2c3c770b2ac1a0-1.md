# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-dd2c3c770b2ac1a0)

<!-- hyra:body -->
Applicability to HYM072: the paper's success is in the weighted/stoquastic-term model, with arbitrary coefficients and several local term types. HYM072 fixes one two-qubit stoquastic matrix $h$ and allows only distinct unit-weight occurrences. Hecker's generic compiler can compile a finite weighted set only after rounding and adds selector qubits, increasing locality; the positive singleton corollary applies only to one repeated positive-weight interaction and itself adds one selector qubit. Thus Waite–Bremner does not answer the present two-local fixed-interaction question. It nevertheless gives a toolkit for Route H/D: try to emulate Equation (7)'s C/D $\rho$-gadgets by Hecker-style multiplicities of one fixed $h$ while retaining the needed $\sqrt{\Delta}$-to-$\Delta$ ratios and correction terms. Route S is narrower: two-localize the already compiled selector $g_S$.
<!-- hyra:end-body -->
