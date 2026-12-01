# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0eb25fddd84b4a78)

<!-- hyra:body -->
{
  "accepted": true,
  "published": true,
  "fact_id": "9faf9ff3c4db0af3",
  "verdict": "correct",
  "raw_verification": {
    "verification_report": {
      "summary": "Verified the Fourier normalization identities directly and checked the deterministic support and tail bounds from a minimizing s-support. In the sparse branch, F014 applies for each fixed threshold to the tau-independent least-squares sample and simultaneously over all supports used by the adaptive decoder. For the locator, I conditioned on the least-squares samples in E_ls; then each residual call has Fourier norm at most its supplied M, while the algorithm accepts only ratios kappa >= 1 with cumulative total at most K, so F015's cap-bank statement applies conditionally to the independent preallocated bank. The induction over rounds was checked: support containment in Omega, threshold and norm-bound invariants, locator soundness and completeness, the missing-frequency estimate, and the accepted-ratio bound 1088s+29750s=30838s\u003c31000s. This gives no abort and finite termination; the tau=0 branch exits only with M=0 and returns x on the good event, while for tau>0 the loop exits at T_min. The terminal completeness argument, residual L2 bound, coefficient-estimator variance, Chebyshev estimate, median binomial tail and union bound were checked and yield support \u003c17s and l-infinity error \u003ctau/2 with probability at least the stated union-bound value. The query and operation accounting was also checked, including duplicate deletion, abort paths, the empty least-squares call, the disjoint cap-bank reads, final estimation, and the full-FFT branch with N bounded polynomially when Q0>=N. No literature dependency beyond the two supplied active facts is used; remaining steps are elementary.",
      "critical_errors": [],
      "gaps": []
    },
    "verdict": "correct",
    "repair_hints": ""
  },
  "verification_report": {
    "summary": "Verified the Fourier normalization identities directly and checked the deterministic support and tail bounds from a minimizing s-support. In the sparse branch, F014 applies for each fixed threshold to the tau-independent least-squares sample and simultaneously over all supports used by the adaptive decoder. For the locator, I conditioned on the least-squares samples in E_ls; then each residual call has Fourier norm at most its supplied M, while the algorithm accepts only ratios kappa >= 1 with cumulative total at most K, so F015's cap-bank statement applies conditionally to the independent preallocated bank. The induction over rounds was checked: support containment in Omega, threshold and norm-bound invariants, locator soundness and completeness, the missing-frequency estimate, and the accepted-ratio bound 1088s+29750s=30838s\u003c31000s. This gives no abort and finite termination; the tau=0 branch exits only with M=0 and returns x on the good event, while for tau>0 the loop exits at T_min. The terminal completeness argument, residual L2 bound, coefficient-estimator variance, Chebyshev estimate, median binomial tail and union bound were checked and yield support \u003c17s and l-infinity error \u003ctau/2 with probability at least the stated union-bound value. The query and operation accounting was also checked, including duplicate deletion, abort paths, the empty least-squares call, the disjoint cap-bank reads, final estimation, and the full-FFT branch with N bounded polynomially when Q0>=N. No literature dependency beyond the two supplied active facts is used; remaining steps are elementary.",
    "critical_errors": [],
    "gaps": []
  },
  "repair_hints": "",
  "run_id": "redacted-run",
  "stage": "published"
}
<!-- hyra:end-body -->
