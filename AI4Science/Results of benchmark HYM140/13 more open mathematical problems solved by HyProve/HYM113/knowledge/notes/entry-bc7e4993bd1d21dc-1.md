# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bc7e4993bd1d21dc)

<!-- hyra:body -->
The lower-bound appendix derives the exact-recovery nonadaptive lower bound Omega(s log(2^{d+1}/s)) via slice-supported parities; it does not determine eps dependence. The finite-group extension in Section 7 uses shifts that reveal residues mod q_i and is stated with order-dependent costs; for Z_{q}^r with prime power q=2^a, querying all q shifts would not meet poly(log N). Thus it is not an immediate replacement for the subgroup-chain construction of Cheraghchi–Lyu. The threshold-free peeling idea is nevertheless important: bucket counts and estimation-table sizes are chosen without tau; thresholds lambda_r only enter correctness. A potential bridge is to reproduce a fixed-bucket, analysis-only-threshold schedule inside Cheraghchi–Lyu's dyadic subgroup tree while keeping query cost polynomial in log N=a d. The complex-versus-real restriction is another interface to check before using this as a black box even for a=1.
<!-- hyra:end-body -->
