# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-b2bae1c49f7ea739)

<!-- hyra:body -->
Concrete rejected formula: W=ceil((m/(2rho*epsilon))*(epsilon/m+delta B+omega^2 m B^2/epsilon)) fails when c=epsilon/m>1; for h=100, g=16, epsilon=2 it gives W too small. Working repair: take a common W satisfying 2rho W >= omega^2 v_i^2/(epsilon/m)+delta v_i for all i by replacing v_i with B. Alternatively cap epsilon<=min(g/8,1), but the monotone direct bound is cleaner. The acceptance V007 confirms the direct method. The lesson is not about the main proposition being true or false.
<!-- hyra:end-body -->
