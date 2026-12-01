# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b66d7374c25cf7ba)

<!-- hyra:body -->
Implementation summary persisted in the proof: choose Q>=2k; if N<=Q query all and FFT; otherwise run two CL Theorem 32 anchors and select one with CL Lemma 35, apply F003 with A=10^4 and psi=eps/100 to the preallocated residual pilot, assign B_j=2^j E_p afterwards, decode two preallocated CL Theorem 1 banks for every grid index with tail accuracy eps/100 and c=2, then perform one final independent Lemma 35 selection with eta=eps/100. Failure is at most 1/50+1/50+1/100=1/20; final squared amplification is at most (1+eps/40)^2(1+eps/100)<=1+eps.
<!-- hyra:end-body -->
