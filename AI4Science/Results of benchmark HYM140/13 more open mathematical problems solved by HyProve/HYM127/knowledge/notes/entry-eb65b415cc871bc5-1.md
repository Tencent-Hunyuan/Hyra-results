# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eb65b415cc871bc5)

<!-- hyra:body -->
Primary PDF: Noah G. Singer, Madhur Tulsiani, and Santhoshini Velusamy, "A dichotomy theorem for approximating CSPs in random-order streams", STOC 2027 submission #139 (2026), operator-provided release URL. The initial extract shows Section 11.4 uses lazy guesses for m, root reservoirs, and exact rational arithmetic; its stated space is O(L log(m+2) log(n+m+2)) bits and O(log^3(n+m+2)) in Theorem 1.1. The current problem specifically requires O_{q,k,Gamma,c,eps}(log n) bits including seeds and counters, so merely transcribing the source algorithm would not solve the target. The source may still supply the crucial mathematical reductions: Yoshida local LP algorithm -> bounded-degree neighborhood type distribution -> random exploration distribution -> stream estimator. Need track all parameters, especially any hidden L=Theta(log n) or dependence on m, and separate mathematical approximation error from implementation-space overhead.
<!-- hyra:end-body -->
