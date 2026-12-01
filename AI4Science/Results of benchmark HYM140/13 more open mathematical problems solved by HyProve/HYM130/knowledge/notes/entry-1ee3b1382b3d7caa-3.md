# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1ee3b1382b3d7caa)

<!-- hyra:body -->
Detailed round-3 diagnostics (non-factual).

F011 fact cf3a02e554c1a2dc proves the uniform lambda statement for the explicitly fixed cutoff profile used there, with \u0001='F011 proof'\u0001 transition width of order 1/s in isotropic coordinates. It is active and was already recorded in revision 2 of this report. F004 remains the separate structural fixed-lambda convex hull-of-spikes fact. The stored TASK.md still describes the pre-F011 assignment; official R005 revision 4 and main report P014 revision 2 now say high5 should work on general product measures beyond the specified family.

I tested two natural one-level selectors for that broader product route.

1. Capped excess L1. For a coordinate base a and cap b, consider A={sum_i (|x_i|-a)_+ <= L, |x_i|<=b for all i}. If the b-box has product mass >c, continuity/Markov on the truncated excess can give product mass at least c for some L<b-a. Convexity and symmetry are fine. The deterministic gradient estimate is the issue: if a high score at level D is reached inside a very thin transition of physical width w<<b-a, then the L1 bound alone allows O(L/w) coordinates at that depth, and L may be much larger than w. Hence this selector cannot by itself certify O_c(n) on arbitrary product factors.

2. Capped F004 shallow hull. Let A=conv([-a,a]^n plus signed spikes of depth a+L on supports of size <=k) intersect [-b,b]^n. The cap removes the overshoot spike from the pointwise set, while the F004 signed-weight argument still bounds the number of coordinates outside [-a,a] by <k(1+L/a). To make the shell include [a,b] while preserving inactive-coordinate mass, T=gamma/n and L≈(b-a)/T are needed if one insists on a fixed interpolation weight. In the original affine-tail family one can arrange b-a=O_c(lambda/n), k=O_c(lambda), and s lambda=O(n). In arbitrary products, b may be the coordinate quantile with total tail <H and a a derivative-safe box with derivative O(sqrt n); the product k(b)*n(b-a) need not be uniformly bounded. Choosing a closer base gives a larger derivative on the entire n-coordinate base box, so a one-level box-plus-spike argument does not close the general case.

A useful stress family to test (heuristic, not a theorem): take a one-dimensional even convex potential with a long early segment so that the tail load at the start of a ramp is n^alpha, then on [a,a+h] let v'(a+u)=D_n u/h with D_n between sqrt n and n and D_n h=Theta(log n), followed by an affine segment. For D_n=n^{3/4}, h=n^{-3/4} log n, most of the ramp mass lies at width h/sqrt(log n), tail load can be tuned to fall from order n^{1/4} to O(1), and the total excess expectation is heuristically order n^{-1/2} sqrt(log n). The capped L1 selector then has L/h of order n^{1/4}/sqrt(log n); the capped one-level hull has k of order n^{1/4} and L of order n^{1/4} log n up to c-dependent shrink factors. These quantitative selector estimates show why current proofs fail, but they do not prove a lower bound because another multiscale symmetric convex set might work.

Next work should either construct an abstract multiscale capped selector that preserves a recursively selected inner body under small homothetic shrinking, or prove that the stress family forces every symmetric convex mass-c set to contain many high-score coordinates. A successful general product upper would likely need to go beyond a single box base; a successful lower must rule out all shallow-shrink and tilted convex selectors. No numerical/symbolic computation was used.
<!-- hyra:end-body -->
