# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-1e0ba6a4de7a436f)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the candidate as an ordinary verification with no supplied predecessor facts. The pinned diagonal and active two-step products are mostly reproducible, but the submitted proof is not valid. The decisive defect is display (1): the bound on lambda_min(K) has an extra factor 1/S, and the final comparison with the formal eigenvalue at the stated s_min depends on this false bound. The proof also redefines the already fixed constant kappa with an incompatible value and justifies a key variational comparison by a false Loewner-order assertion. The final asymptotic consequence is not fully self-contained.",
      "critical_errors": [
        {
          "location": "Display (1), immediately after the claim 0 \u003c= B_t \u003c= 2S_0 I",
          "issue": "From K = -R/(gamma L) * sum_t B_t and B_t \u003c= 2S_0 I, the valid operator estimate is -K \u003c= (2MRS_0)/(gamma L) I, hence 0 \u003c= -mu \u003c= (2MRS_0)/(gamma L). There is no factor 1/S. The displayed inequality 0 \u003c= -mu \u003c= (2MRS_0)/(gamma L S) is false: for M=R=1 and a work vector in the 2S_0-eigenvector of B_1, such as (|01>+|10>)/sqrt(2) on the occurrence pair, one has -mu = 2S_0/(gamma L), while S>=2. The later deduction -mu \u003c= kappa S/2 from S>=s_min therefore has no valid basis."
        },
        {
          "location": "First sentence of the proof and the paragraph defining (4)",
          "issue": "The statement already fixes kappa = p^2/(2p+18gamma). The proof first sets kappa = p^2/(p+17gamma/4), which is a different positive number for p,gamma>0, and then later says 'Define therefore kappa := p^2/(2p+18gamma)'. Thus the same fixed symbol is assigned two incompatible values before being used in s_min."
        },
        {
          "location": "Paragraph beginning 'Thus, with a := ...', especially 'the compression is bounded above in Loewner order'",
          "issue": "The actual 2x2 relative compression is M=[[0,c],[c,d]] with c\u003c=-b\u003c0 and d\u003c=a. It is not dominated in Loewner order by the displayed N=[[0,-b],[-b,a]] when c\u003c-b: N-M=[[0,-b-c],[-b-c,a-d]] has determinant -(-b-c)^2\u003c0, hence is not positive semidefinite. The desired least-eigenvalue conclusion can be obtained by testing the positive ground vector of N, but that Rayleigh argument is not supplied; the proof instead gives an invalid Loewner justification."
        }
      ],
      "gaps": [
        {
          "location": "Statement, final 'Consequently ... polynomially many ... spectrally accurate' sentence",
          "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The concluding consequence uses 'polynomially many', 'R-balanced', and 'spectrally accurate' without specifying the asymptotic input-size parameter, the definition of R-balanced, or the accuracy tolerance."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Correct display (1) to -mu \u003c= 2MRS_0/(gamma L) and then supply an argument that actually dominates lambda_min(K) under the intended threshold. With the present two-level trial vector, a sufficient replacement is s_min >= 4MRS_0/(gamma L kappa), or uniformly in L, s_min >= 4MRS_0/(gamma kappa), so the currently displayed fixed threshold does not follow from this proof; if that threshold is to be retained, a stronger lower/upper energy argument is required. Remove the initial incompatible definition of kappa and use the statement's kappa throughout. Replace the false Loewner comparison by an explicit Rayleigh-vector or 2x2 monotonicity argument. Finally, either delete the qualitative asymptotic sentence or formalize 'polynomially many' and 'spectrally accurate' with a precise parameter and error scale."
  },
  "verification_report": {
    "summary": "I checked the candidate as an ordinary verification with no supplied predecessor facts. The pinned diagonal and active two-step products are mostly reproducible, but the submitted proof is not valid. The decisive defect is display (1): the bound on lambda_min(K) has an extra factor 1/S, and the final comparison with the formal eigenvalue at the stated s_min depends on this false bound. The proof also redefines the already fixed constant kappa with an incompatible value and justifies a key variational comparison by a false Loewner-order assertion. The final asymptotic consequence is not fully self-contained.",
    "critical_errors": [
      {
        "location": "Display (1), immediately after the claim 0 \u003c= B_t \u003c= 2S_0 I",
        "issue": "From K = -R/(gamma L) * sum_t B_t and B_t \u003c= 2S_0 I, the valid operator estimate is -K \u003c= (2MRS_0)/(gamma L) I, hence 0 \u003c= -mu \u003c= (2MRS_0)/(gamma L). There is no factor 1/S. The displayed inequality 0 \u003c= -mu \u003c= (2MRS_0)/(gamma L S) is false: for M=R=1 and a work vector in the 2S_0-eigenvector of B_1, such as (|01>+|10>)/sqrt(2) on the occurrence pair, one has -mu = 2S_0/(gamma L), while S>=2. The later deduction -mu \u003c= kappa S/2 from S>=s_min therefore has no valid basis."
      },
      {
        "location": "First sentence of the proof and the paragraph defining (4)",
        "issue": "The statement already fixes kappa = p^2/(2p+18gamma). The proof first sets kappa = p^2/(p+17gamma/4), which is a different positive number for p,gamma>0, and then later says 'Define therefore kappa := p^2/(2p+18gamma)'. Thus the same fixed symbol is assigned two incompatible values before being used in s_min."
      },
      {
        "location": "Paragraph beginning 'Thus, with a := ...', especially 'the compression is bounded above in Loewner order'",
        "issue": "The actual 2x2 relative compression is M=[[0,c],[c,d]] with c\u003c=-b\u003c0 and d\u003c=a. It is not dominated in Loewner order by the displayed N=[[0,-b],[-b,a]] when c\u003c-b: N-M=[[0,-b-c],[-b-c,a-d]] has determinant -(-b-c)^2\u003c0, hence is not positive semidefinite. The desired least-eigenvalue conclusion can be obtained by testing the positive ground vector of N, but that Rayleigh argument is not supplied; the proof instead gives an invalid Loewner justification."
      }
    ],
    "gaps": [
      {
        "location": "Statement, final 'Consequently ... polynomially many ... spectrally accurate' sentence",
        "issue": "Hard Prohibition P6: statement is not self-contained; the reader cannot determine the hypotheses from the statement alone. The concluding consequence uses 'polynomially many', 'R-balanced', and 'spectrally accurate' without specifying the asymptotic input-size parameter, the definition of R-balanced, or the accuracy tolerance."
      }
    ]
  },
  "repair_hints": "Correct display (1) to -mu \u003c= 2MRS_0/(gamma L) and then supply an argument that actually dominates lambda_min(K) under the intended threshold. With the present two-level trial vector, a sufficient replacement is s_min >= 4MRS_0/(gamma L kappa), or uniformly in L, s_min >= 4MRS_0/(gamma kappa), so the currently displayed fixed threshold does not follow from this proof; if that threshold is to be retained, a stronger lower/upper energy argument is required. Remove the initial incompatible definition of kappa and use the statement's kappa throughout. Replace the false Loewner comparison by an explicit Rayleigh-vector or 2x2 monotonicity argument. Finally, either delete the qualitative asymptotic sentence or formalize 'polynomially many' and 'spectrally accurate' with a precise parameter and error scale.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
