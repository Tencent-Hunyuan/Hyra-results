# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-ec9c56088bd440fc)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement's hypotheses and the cited predecessors. Predecessor 94ba8f605762a342 applies to any exact monic minimizer and gives the needed reversed-polynomial convergence and minimality; predecessor 4ab980884318cf88 applies to that reversed minimizer and gives zeros in the closed unit disc. The logarithmic-derivative coefficient argument correctly yields S_{l,n}-> -s and hence normalized positive and conjugate power sums tend to 0. However, the weak-convergence step uses an invalid inequality to replace powers by angular powers after variable radial weights are discarded. Therefore the displayed proof does not establish the claimed Fourier moment convergence or the final weak-* limit.",
      "critical_errors": [
        {
          "location": "Weak-convergence paragraph beginning 'For a fixed positive l, split S_{l,n} into A_n and B_n', especially the assertion |(1/n) sum_{j in B_n} e^{i l theta_{j,n}}| \u003c= rho^{-l} |(1/n) sum_{j in B_n} zeta_{j,n}^l|.",
          "issue": "This inequality is false. Since e^{i l theta_{j,n}} = r_{j,n}^{-l} zeta_{j,n}^l with r_{j,n}=|zeta_{j,n}| varying in [rho,1], the positive weights r_{j,n}^{-l} cannot be pulled outside the sum. Cancellation of the raw power sum does not imply cancellation after these variable positive weights are applied. For l=1 and any rho\u003c1, choose integers a>b>0 with b/a >= rho; take a points zeta=b/a and b points zeta=-1. All are in B_n, the raw normalized sum is 0, but the angular normalized sum is (a-b)/(a+b)>0. Thus the claimed angular moment convergence is not justified."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Repair the angular-moment step by controlling the variable radial weights. One route is to choose the trigonometric polynomial Q first, then choose rho in (0,1) close enough to satisfy both the radial uniform-continuity estimate and sum_{0\u003c|l|\u003c=L} |c_l|(1-rho^{|l|}) \u003c epsilon. For j in B_n, compare e^{i l theta_{j,n}} with zeta_{j,n}^l by |e^{i l theta_{j,n}} - zeta_{j,n}^l| = 1-r_{j,n}^l \u003c= 1-rho^l, and similarly for conjugates; then use the proved decay of (1/n) sum_{B_n} zeta^l and N_n(rho)/n -> 0 before passing to the limit."
  },
  "verification_report": {
    "summary": "I checked the statement's hypotheses and the cited predecessors. Predecessor 94ba8f605762a342 applies to any exact monic minimizer and gives the needed reversed-polynomial convergence and minimality; predecessor 4ab980884318cf88 applies to that reversed minimizer and gives zeros in the closed unit disc. The logarithmic-derivative coefficient argument correctly yields S_{l,n}-> -s and hence normalized positive and conjugate power sums tend to 0. However, the weak-convergence step uses an invalid inequality to replace powers by angular powers after variable radial weights are discarded. Therefore the displayed proof does not establish the claimed Fourier moment convergence or the final weak-* limit.",
    "critical_errors": [
      {
        "location": "Weak-convergence paragraph beginning 'For a fixed positive l, split S_{l,n} into A_n and B_n', especially the assertion |(1/n) sum_{j in B_n} e^{i l theta_{j,n}}| \u003c= rho^{-l} |(1/n) sum_{j in B_n} zeta_{j,n}^l|.",
        "issue": "This inequality is false. Since e^{i l theta_{j,n}} = r_{j,n}^{-l} zeta_{j,n}^l with r_{j,n}=|zeta_{j,n}| varying in [rho,1], the positive weights r_{j,n}^{-l} cannot be pulled outside the sum. Cancellation of the raw power sum does not imply cancellation after these variable positive weights are applied. For l=1 and any rho\u003c1, choose integers a>b>0 with b/a >= rho; take a points zeta=b/a and b points zeta=-1. All are in B_n, the raw normalized sum is 0, but the angular normalized sum is (a-b)/(a+b)>0. Thus the claimed angular moment convergence is not justified."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Repair the angular-moment step by controlling the variable radial weights. One route is to choose the trigonometric polynomial Q first, then choose rho in (0,1) close enough to satisfy both the radial uniform-continuity estimate and sum_{0\u003c|l|\u003c=L} |c_l|(1-rho^{|l|}) \u003c epsilon. For j in B_n, compare e^{i l theta_{j,n}} with zeta_{j,n}^l by |e^{i l theta_{j,n}} - zeta_{j,n}^l| = 1-r_{j,n}^l \u003c= 1-rho^l, and similarly for conjugates; then use the proved decay of (1/n) sum_{B_n} zeta^l and N_n(rho)/n -> 0 before passing to the limit.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
