# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f21a8dfd518b448b)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The statement and proof were read in order and the supplied predecessor hypotheses were checked. F008 and F009 apply to the two initial data under the stated assumptions, and F014 is a valid linear-positivity predecessor. However, the proof invokes F014 for the smoothed vertical derivative with an initial datum that is not shown to be bounded, and this boundedness is false under the stated Phi hypotheses. The proof also claims full C3 regularity of the inverse on the time-space-level domain while establishing only fixed-time spatial C3 regularity plus limited time regularity. Thus the submitted proof does not justify the theorem as stated.",
      "critical_errors": [
        {
          "location": "Proof, Section 1, paragraph beginning 'Next, u^epsilon is vertically strictly decreasing', displayed formula for w0^epsilon",
          "issue": "The proof asserts that w0^epsilon(y,z)=epsilon^{-1} Phi'((gamma(y)-z)/epsilon) is bounded and positive, differentiates the Duhamel formula from t=0, and then applies predecessor 8585ca3454ecfacd. The hypotheses on Phi do not imply Phi' belongs to L-infinity: a positive continuous integrable derivative can have arbitrarily narrow tall spikes while Phi remains strictly between 0 and 1, has the two limits, and satisfies the required L1 distance condition. Hence w0^epsilon need not be a bounded initial datum, as required by predecessor 8585ca3454ecfacd, and the displayed mild equation for w^epsilon from time 0 is not justified by the cited result. This leaves the strict vertical decrease of u^epsilon, and therefore the asserted smooth inverse and quotient statements depending on it, unproved in the written argument."
        }
      ],
      "gaps": [
        {
          "location": "Proof, Section 1 regularity paragraphs and Section 2, sentence 'This formula applies to X^epsilon and X, since both now have the required C3 regularity'",
          "issue": "The written regularity argument proves at most that v(t,.) is C3 in the spatial variables for each fixed t and that the first spatial derivatives p and w are C^{2,1}. It does not prove that the inverse X(t,y,lambda) is C3 on the whole open set (0,infinity) x R^n x (0,1), nor the joint time continuity and mixed time-space/level derivative facts used to differentiate the level equation and to treat K0 as compact in Section 4. Predecessor F009 only supplies fixed-time C1 regularity in y. With f merely C2, the additional bootstrapping needed for several time derivatives is not supplied."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Repair the vertical-derivative argument without assuming an unstated bound on Phi': for example, compare bounded vertical translates first, obtain strict monotonicity under shifts using the linear predecessor, then at a positive time s verify that -partial_N u^epsilon(s) is bounded, nonnegative and nonzero from the vertical limits, and apply F014 on [s,T] to get positivity for later times; justify the linear equation for that derivative by differentiating the Duhamel representation from s>0 rather than from 0. Separately, either strengthen the reaction regularity and prove the full parabolic joint regularity needed for X in C3 on the time-space-level domain, or weaken the statement to the regularity actually available, explicitly proving the continuity and C^{2,1} properties of R_i and of X used in the level-coordinate derivation and compactness argument."
  },
  "verification_report": {
    "summary": "The statement and proof were read in order and the supplied predecessor hypotheses were checked. F008 and F009 apply to the two initial data under the stated assumptions, and F014 is a valid linear-positivity predecessor. However, the proof invokes F014 for the smoothed vertical derivative with an initial datum that is not shown to be bounded, and this boundedness is false under the stated Phi hypotheses. The proof also claims full C3 regularity of the inverse on the time-space-level domain while establishing only fixed-time spatial C3 regularity plus limited time regularity. Thus the submitted proof does not justify the theorem as stated.",
    "critical_errors": [
      {
        "location": "Proof, Section 1, paragraph beginning 'Next, u^epsilon is vertically strictly decreasing', displayed formula for w0^epsilon",
        "issue": "The proof asserts that w0^epsilon(y,z)=epsilon^{-1} Phi'((gamma(y)-z)/epsilon) is bounded and positive, differentiates the Duhamel formula from t=0, and then applies predecessor 8585ca3454ecfacd. The hypotheses on Phi do not imply Phi' belongs to L-infinity: a positive continuous integrable derivative can have arbitrarily narrow tall spikes while Phi remains strictly between 0 and 1, has the two limits, and satisfies the required L1 distance condition. Hence w0^epsilon need not be a bounded initial datum, as required by predecessor 8585ca3454ecfacd, and the displayed mild equation for w^epsilon from time 0 is not justified by the cited result. This leaves the strict vertical decrease of u^epsilon, and therefore the asserted smooth inverse and quotient statements depending on it, unproved in the written argument."
      }
    ],
    "gaps": [
      {
        "location": "Proof, Section 1 regularity paragraphs and Section 2, sentence 'This formula applies to X^epsilon and X, since both now have the required C3 regularity'",
        "issue": "The written regularity argument proves at most that v(t,.) is C3 in the spatial variables for each fixed t and that the first spatial derivatives p and w are C^{2,1}. It does not prove that the inverse X(t,y,lambda) is C3 on the whole open set (0,infinity) x R^n x (0,1), nor the joint time continuity and mixed time-space/level derivative facts used to differentiate the level equation and to treat K0 as compact in Section 4. Predecessor F009 only supplies fixed-time C1 regularity in y. With f merely C2, the additional bootstrapping needed for several time derivatives is not supplied."
      }
    ]
  },
  "repair_hints": "Repair the vertical-derivative argument without assuming an unstated bound on Phi': for example, compare bounded vertical translates first, obtain strict monotonicity under shifts using the linear predecessor, then at a positive time s verify that -partial_N u^epsilon(s) is bounded, nonnegative and nonzero from the vertical limits, and apply F014 on [s,T] to get positivity for later times; justify the linear equation for that derivative by differentiating the Duhamel representation from s>0 rather than from 0. Separately, either strengthen the reaction regularity and prove the full parabolic joint regularity needed for X in C3 on the time-space-level domain, or weaken the statement to the regularity actually available, explicitly proving the continuity and C^{2,1} properties of R_i and of X used in the level-coordinate derivation and compactness argument.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
