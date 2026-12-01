# Intuition — explanatory, not an additional fact

[Back to knowledge](../../KNOWLEDGE.md#fact-ce79e820aa510f48)

<!-- hyra:body -->
First get a constant-factor k-sparse anchor. Its residual has best-2k error at most the true best-k error, so F003 either certifies that the anchor is already $(1+O(\varepsilon))$-good or produces a logarithmic dyadic list containing a two-sided estimate of the true tail norm. Run the tail-oracle theorem for every preallocated grid index, amplify failures, and choose the best proper candidate by an independent comparison sampler. The full-FFT branch covers $2k\ge N$ and the $N$-cap.
<!-- hyra:end-body -->
