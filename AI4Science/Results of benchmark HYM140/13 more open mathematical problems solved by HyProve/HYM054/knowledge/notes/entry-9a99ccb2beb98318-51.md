# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-9a99ccb2beb98318)

<!-- hyra:body -->
F103 was published as V162 after the previous pass. Its raw receipt explicitly contains accepted=true, published=true, fact_id fb519f72f0d4376d and a full verification report; the predecessor list and current active status were exact-queried. The direct bridge arithmetic was rechecked textually in this pass: for b=a/zeta, x=(b+1)/(b-1), one has 1/(1-b)=-(x-1)/2=(1-x)/2 and (w-a)/(zeta-a)=1+mu(x-1) with mu=(1-w/zeta)/2; writing t=(1+iX)/(1-iX) gives mu=-iX/(1-iX) and the real A_x form. Exponent scaling uses Lambda=min s_k>0, Q=m Lambda=min m s_k, so QR integers and Lambda>=1. The strictness inequalities H>=1 and H>|1-y| for Re y>0 are elementary and already isolated in R020. No numerical or symbolic computation was run. The only new lifecycle uncertainty is whether controller full completion revalidation treats anaphoric predecessor references in active F078/F068/F072 as inadmissible; V163 says ordinary fact-review does not. Decision: do not duplicate the all-boundary/foundation chain pre-emptively; use published active facts and respond to concrete controller feedback if it appears.
<!-- hyra:end-body -->
