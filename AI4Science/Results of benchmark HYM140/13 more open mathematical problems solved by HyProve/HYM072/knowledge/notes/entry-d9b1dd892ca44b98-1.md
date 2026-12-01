# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-d9b1dd892ca44b98)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "90f6acb5e94da905",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Read the proof sequentially and checked the argument in detail. The first-order block/Schur-complement lemma is valid, including the upper bound, lower resolvent bound and Schur-complement positivity. The dimer penalty claims follow from triangle-freeness and Gamma=N^2+1>2|E|: nonpositive states have no occupied distance-two pair, components are singletons or edges, the ground space is spanned by all r-dimers, nonzero excited energies are at least one, and deleting an endpoint of a dimer gives energy exactly one. The truncation by theta gives a g/32 operator-norm error when t*\u003ctheta, zero otherwise, and the stated inverse bound when t*>0. For the inner gadget on K=B_{2m}+B_{2m-1}, I checked all F076 hypotheses: P is nonzero on promised instances, PVP=0, PDQ=0, QH0Q>=Q, the norm bounds by Lambda0 hold, and K>=Xi>=10^4Lambda0^4. The effective operator computation correctly produces t*PN_UP+t*sum PW_uvP and hence PDP-PVSVP=H*. The outer occupation penalty G1 vanishes exactly on K and is at least two off K; the norm estimate for E_inner by Lambda1 is sufficient, and Theta is large enough for the first-order lemma, giving the claimed g/16 outer error. The final conversion to Z-basis TIM data was checked term by term, including N_U^2=N_U+2sum n_un_v, the one-body coefficients C_u, pair coefficients C_uv, J_uv, ell_u, h_u, constant c, omitted zero supports, padding, and shifted thresholds. The target promise bounds follow from R\u003c=Rmax, the displayed coefficient inequalities, monotonicity and M>=N; the output gap and polynomial bit-length claims were also checked. No uncited external theorem is used; F076 is applied within its stated hypotheses, and the dimer mechanism is re-proved in the text.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Read the proof sequentially and checked the argument in detail. The first-order block/Schur-complement lemma is valid, including the upper bound, lower resolvent bound and Schur-complement positivity. The dimer penalty claims follow from triangle-freeness and Gamma=N^2+1>2|E|: nonpositive states have no occupied distance-two pair, components are singletons or edges, the ground space is spanned by all r-dimers, nonzero excited energies are at least one, and deleting an endpoint of a dimer gives energy exactly one. The truncation by theta gives a g/32 operator-norm error when t*\u003ctheta, zero otherwise, and the stated inverse bound when t*>0. For the inner gadget on K=B_{2m}+B_{2m-1}, I checked all F076 hypotheses: P is nonzero on promised instances, PVP=0, PDQ=0, QH0Q>=Q, the norm bounds by Lambda0 hold, and K>=Xi>=10^4Lambda0^4. The effective operator computation correctly produces t*PN_UP+t*sum PW_uvP and hence PDP-PVSVP=H*. The outer occupation penalty G1 vanishes exactly on K and is at least two off K; the norm estimate for E_inner by Lambda1 is sufficient, and Theta is large enough for the first-order lemma, giving the claimed g/16 outer error. The final conversion to Z-basis TIM data was checked term by term, including N_U^2=N_U+2sum n_un_v, the one-body coefficients C_u, pair coefficients C_uv, J_uv, ell_u, h_u, constant c, omitted zero supports, padding, and shifted thresholds. The target promise bounds follow from R\u003c=Rmax, the displayed coefficient inequalities, monotonicity and M>=N; the output gap and polynomial bit-length claims were also checked. No uncited external theorem is used; F076 is applied within its stated hypotheses, and the dimer mechanism is re-proved in the text.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
