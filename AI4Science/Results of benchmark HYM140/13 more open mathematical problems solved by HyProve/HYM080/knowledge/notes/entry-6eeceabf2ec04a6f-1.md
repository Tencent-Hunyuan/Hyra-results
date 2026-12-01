# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6eeceabf2ec04a6f)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement hypotheses against the supplied F009, F014, F017, F033, F034 and F040 facts and read the proof in written order. The broken-line bound, comparison estimates, reflection argument, fixed-time localization, linearization by F034, and final use of (W) are coherent; the later bounds (15)-(18) contain the distinction actually needed by the argument. However, display (14) as written asserts an eta-bound on all of R^N, including E, whereas the preceding paragraph justified that bound only on E^c. Since eta is arbitrarily small and the hypotheses do not imply that the fixed-time level graphs are globally eta-flat, this written claim is not certified. I therefore cannot accept the proof as submitted, even though the subsequent chain uses the correct outside/inside distinctions.",
      "critical_errors": [
        {
          "location": "Proof, display (14), immediately after the definition of the compact set E",
          "issue": "The display states |v_i(tau,x)| \u003c= eta*w(tau,x)*1_{E^c}(x) + eta*w(tau,x)*1_E(x), hence |v_i(tau,x)| \u003c= eta*w(tau,x) everywhere. The argument immediately before it proves this only for x outside E. For x in E, the available bound is the later display (16), |v_i(tau,x)| \u003c= L_tau*w(tau,x). Because eta=epsilon/(2n) is chosen before E and can be arbitrarily small, while L_tau need not be \u003c= eta, the eta-bound on E is an invalid step in the written proof."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Correct display (14) by replacing the second coefficient eta on E by L_tau, so it reads |v_i(tau,x)| \u003c= eta*w(tau,x)*1_{E^c}(x) + L_tau*w(tau,x)*1_E(x), or delete (14). Then proceed exactly with the already displayed outside bound (15), the global bound (16), and the positivity arguments giving (17)-(19); (W) then controls W_E/w for the chosen compact E."
  },
  "verification_report": {
    "summary": "I checked the statement hypotheses against the supplied F009, F014, F017, F033, F034 and F040 facts and read the proof in written order. The broken-line bound, comparison estimates, reflection argument, fixed-time localization, linearization by F034, and final use of (W) are coherent; the later bounds (15)-(18) contain the distinction actually needed by the argument. However, display (14) as written asserts an eta-bound on all of R^N, including E, whereas the preceding paragraph justified that bound only on E^c. Since eta is arbitrarily small and the hypotheses do not imply that the fixed-time level graphs are globally eta-flat, this written claim is not certified. I therefore cannot accept the proof as submitted, even though the subsequent chain uses the correct outside/inside distinctions.",
    "critical_errors": [
      {
        "location": "Proof, display (14), immediately after the definition of the compact set E",
        "issue": "The display states |v_i(tau,x)| \u003c= eta*w(tau,x)*1_{E^c}(x) + eta*w(tau,x)*1_E(x), hence |v_i(tau,x)| \u003c= eta*w(tau,x) everywhere. The argument immediately before it proves this only for x outside E. For x in E, the available bound is the later display (16), |v_i(tau,x)| \u003c= L_tau*w(tau,x). Because eta=epsilon/(2n) is chosen before E and can be arbitrarily small, while L_tau need not be \u003c= eta, the eta-bound on E is an invalid step in the written proof."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Correct display (14) by replacing the second coefficient eta on E by L_tau, so it reads |v_i(tau,x)| \u003c= eta*w(tau,x)*1_{E^c}(x) + L_tau*w(tau,x)*1_E(x), or delete (14). Then proceed exactly with the already displayed outside bound (15), the global bound (16), and the positivity arguments giving (17)-(19); (W) then controls W_E/w for the chosen compact E.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
