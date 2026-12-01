# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6dad6ab354ca4abe)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "Ordinary verification: no predecessor facts or definitions were supplied, so every nontrivial input must be explicit in the statement or proved in the candidate. The Cayley-transform comparison in Step 3 is plausible after its assumptions are made explicit, but the candidate cannot be certified as written. The statement imports undefined standing hypotheses and the proof uses them as mathematical premises. Step 2 also has a non-exhaustive endpoint-zero case analysis under the supplied statement, and the sentence asserting that B=1 forces one listed exponent equal to 1 is unjustified unless an additional lower-bound/indecomposability hypothesis is stated or cited. There is further a conflicting definition of D in Step 3. These defects violate the zero-error/zero-gap publication rule.",
      "critical_errors": [
        {
          "location": "Step 1, first paragraph: definitions of L_a, assertion P(z)=c prod_k (z-a_k)^(m s_k), and the claim L_a is well defined because |z/a|\u003c1",
          "issue": "Hard Prohibition P1: cites problem.md as math source. Replace with a specific signed fact_id from the verified facts in the project's KNOWLEDGE.md. The object P, the parameters m,c,a_k,s_k, their integrality/positivity, and the root-location condition |a_k|>=1 are taken from unspecified standing hypotheses rather than from the statement or a supplied predecessor."
        },
        {
          "location": "Step 2, case split after the displayed formula for Y', including the sentence beginning 'if B=1, necessarily...'",
          "issue": "The case split is not exhaustive under the supplied statement: it omits endpoint zeros with 0\u003cB\u003c1, for which the displayed formula gives |Y'(r zeta)H(r zeta)| tending to infinity whenever H(zeta) is nonzero, so the claimed finite radial derivative is false unless an additional restriction such as s_k>=1 is explicitly stated and cited. Moreover B=1 does not imply a single listed factor with exponent 1 absent such a lower-bound/indecomposability hypothesis; repeated factors at zeta may have exponents summing to 1."
        }
      ],
      "gaps": [
        {
          "location": "Statement, opening sentence and final 'Consequently' sentence",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. In particular P,m,c,a_k,s_k, 'same product type', the boundary meaning of 'zero of f', and the class of 'valid local endpoint inequality' are not specified."
        },
        {
          "location": "Step 3, definition of D",
          "issue": "With G defined as prod_{a_k != 1}(1-z/a_k)^{s_k}, the text says both D=G(1) and D=C prod_{a_k != 1}(1-1/a_k)^{s_k}. These differ by the factor C. The later identities f'(1)=-D and u'(1)=-D require the second definition; D must be defined consistently."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Make the statement self-contained: specify m as a positive integer, c nonzero, the roots a_k nonzero, the exponents s_k, |a_k|>=1, m*s_k integral, the meaning of boundary zero and boundary norm, and any needed condition such as s_k>=1; if these come from an earlier project result, cite the relevant signed published fact instead of the problem prompt. If s_k>=1 is intended, state or cite it before using the trichotomy B=0, B=1, B>1; if it is not intended, revise the theorem because the range 0\u003cB\u003c1 gives no finite radial derivative (for example the product with one boundary exponent 1/2). Do not assert that B=1 forces one individual listed exponent unless this is proved; alternatively aggregate all equal-base factors as (1-z/zeta)^B. Correct the definition to D:=C prod_{a_k != zeta}(1-zeta/a_k)^{s_k} in the rotated normalization, and then spell out the transfer argument for both B>1 and B=1, including strictness."
  },
  "verification_report": {
    "summary": "Ordinary verification: no predecessor facts or definitions were supplied, so every nontrivial input must be explicit in the statement or proved in the candidate. The Cayley-transform comparison in Step 3 is plausible after its assumptions are made explicit, but the candidate cannot be certified as written. The statement imports undefined standing hypotheses and the proof uses them as mathematical premises. Step 2 also has a non-exhaustive endpoint-zero case analysis under the supplied statement, and the sentence asserting that B=1 forces one listed exponent equal to 1 is unjustified unless an additional lower-bound/indecomposability hypothesis is stated or cited. There is further a conflicting definition of D in Step 3. These defects violate the zero-error/zero-gap publication rule.",
    "critical_errors": [
      {
        "location": "Step 1, first paragraph: definitions of L_a, assertion P(z)=c prod_k (z-a_k)^(m s_k), and the claim L_a is well defined because |z/a|\u003c1",
        "issue": "Hard Prohibition P1: cites problem.md as math source. Replace with a specific signed fact_id from the verified facts in the project's KNOWLEDGE.md. The object P, the parameters m,c,a_k,s_k, their integrality/positivity, and the root-location condition |a_k|>=1 are taken from unspecified standing hypotheses rather than from the statement or a supplied predecessor."
      },
      {
        "location": "Step 2, case split after the displayed formula for Y', including the sentence beginning 'if B=1, necessarily...'",
        "issue": "The case split is not exhaustive under the supplied statement: it omits endpoint zeros with 0\u003cB\u003c1, for which the displayed formula gives |Y'(r zeta)H(r zeta)| tending to infinity whenever H(zeta) is nonzero, so the claimed finite radial derivative is false unless an additional restriction such as s_k>=1 is explicitly stated and cited. Moreover B=1 does not imply a single listed factor with exponent 1 absent such a lower-bound/indecomposability hypothesis; repeated factors at zeta may have exponents summing to 1."
      }
    ],
    "gaps": [
      {
        "location": "Statement, opening sentence and final 'Consequently' sentence",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. In particular P,m,c,a_k,s_k, 'same product type', the boundary meaning of 'zero of f', and the class of 'valid local endpoint inequality' are not specified."
      },
      {
        "location": "Step 3, definition of D",
        "issue": "With G defined as prod_{a_k != 1}(1-z/a_k)^{s_k}, the text says both D=G(1) and D=C prod_{a_k != 1}(1-1/a_k)^{s_k}. These differ by the factor C. The later identities f'(1)=-D and u'(1)=-D require the second definition; D must be defined consistently."
      }
    ]
  },
  "repair_hints": "Make the statement self-contained: specify m as a positive integer, c nonzero, the roots a_k nonzero, the exponents s_k, |a_k|>=1, m*s_k integral, the meaning of boundary zero and boundary norm, and any needed condition such as s_k>=1; if these come from an earlier project result, cite the relevant signed published fact instead of the problem prompt. If s_k>=1 is intended, state or cite it before using the trichotomy B=0, B=1, B>1; if it is not intended, revise the theorem because the range 0\u003cB\u003c1 gives no finite radial derivative (for example the product with one boundary exponent 1/2). Do not assert that B=1 forces one individual listed exponent unless this is proved; alternatively aggregate all equal-base factors as (1-z/zeta)^B. Correct the definition to D:=C prod_{a_k != zeta}(1-zeta/a_k)^{s_k} in the rotated normalization, and then spell out the transfer argument for both B>1 and B=1, including strictness.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "D(1-z)",
    "G(1)",
    "G(z)",
    "H(rζ)",
    "H(z)",
    "H(ζ)",
    "L_a(z)",
    "L_{a_k}(z)",
    "P(z)",
    "Y(rζ)",
    "Y(z)",
    "a_j",
    "a_k",
    "s_j",
    "s_k"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
