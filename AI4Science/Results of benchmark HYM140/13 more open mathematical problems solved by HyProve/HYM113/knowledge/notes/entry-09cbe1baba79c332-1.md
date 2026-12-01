# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-09cbe1baba79c332)

<!-- hyra:body -->
Version-bound audit of F002 (ID 75441f3cd9389109, revision 1):

The proof represents the whole randomized algorithm by a seed omega and its nonadaptive distinct query set S(omega). For zero input, sigma_k=0, so success forces z=0; define A={z=0 on zero}. The project guarantee gives Pr[A]>=9/10. For spike X^(s)=1 at s only, the Fourier magnitude is 1/N at every frequency, so ||hat X||_2^2=1/N and sigma_k^2=(N-k)/N^2. The hypothesis is equivalent to (1+epsilon)(N-k)<N, so zero output is not within the required factor. If omega in A and s not in S(omega), all queried answers are zero for both inputs; since query locations are fixed before answers and the same seed gives the same subsequent computation on identical transcripts, output on spike is also zero. Therefore Pr[A and s not in S]<=1/10 by the spike guarantee. Then Pr[s in S]>=Pr[A and s in S]>=Pr[A]-Pr[A and s not in S]>=4/5 for every s. Summation yields E|S|>=4N/5. If a number Q bounds all executions, total queries with multiplicity are at least distinct queries, so Q>=E|S|. The 'more generally' expected distinct claim is exactly what is proved. No private or service internals were needed.

No concrete error was found. This is a no-issue manual audit report, not review experience.
<!-- hyra:end-body -->
