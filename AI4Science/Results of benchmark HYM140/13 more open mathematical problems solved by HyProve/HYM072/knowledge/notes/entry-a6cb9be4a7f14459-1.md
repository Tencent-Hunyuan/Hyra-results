# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a6cb9be4a7f14459)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the invocation of the three predecessor facts, the tensor-product chain compression, the off-block estimates, and the final robust replacement. The formal chain estimates are compatible with the cited statements after the announced enlargement of constants. However the last part has an additive-constant mismatch: H_form already contains the chain diagonal approximated by M chi_L + alpha_L K_ZZ, while the replacement gadgets add only their own pin/port constants. The proof defines the final beta as replacement constants plus M chi_L and also writes the replacement sandwich with beta+lambda_min(H_form). That sandwich is not what the replacement theorems yield; with the proof's stated beta it adds an extra M chi_L. Thus the displayed route does not combine with (7) to give the target inequality. I also record the unsupported one-sided upper replacement and the missing globalization of the high-block bound.",
      "critical_errors": [
        {
          "location": "Final replacement paragraph; definition of beta as M chi_L plus F096/port constants and the displayed inequality beta+lambda_min(H_form)-(m+2M)epsilon_port \u003c= lambda_min(H_out) \u003c= beta+lambda_min(H_form).",
          "issue": "Let beta_repl be the sum of the constants actually supplied by the F096 pin gadget and the one-body port gadgets. Sequential application gives lambda_min(H_out) approximated by beta_repl+lambda_min(H_form) (with the corresponding port errors). Since H_form includes the whole chains, estimate (7) compares lambda_min(H_form) with M chi_L+alpha_L lambda_min(K_A+K_ZZ). The target offset should therefore be beta=beta_repl+M chi_L, but the replacement comparison must then be written with beta-M chi_L+lambda_min(H_form). The proof instead uses beta+lambda_min(H_form). Consequently the final comparison contains lambda_min(H_form)-alpha_L lambda_min(K_A+K_ZZ) rather than lambda_min(H_form)-(M chi_L+alpha_L lambda_min(K_A+K_ZZ)); M chi_L is generally not bounded by the allowed error."
        },
        {
          "location": "Same paragraph, assertion that each one-body replacement has only lower loss, leading to the upper bound lambda_min(H_out) \u003c= beta+lambda_min(H_form) with no accumulated error.",
          "issue": "The active port fact a7dc7102a5fa4d11 supplies only the absolute bound |lambda_min(H_port+Y)-(B+lambda_min(Y+theta A+rho Z))| \u003c= epsilon. It does not grant the stronger one-sided upper bound with zero error. Composing m+2M such facts therefore requires an upper accumulated +(m+2M)epsilon_port term unless a separate stronger property of the predecessor proof is established."
        }
      ],
      "gaps": [
        {
          "location": "Inequality (5), lower-bounding the high block of H_form.",
          "issue": "Y contains X terms, so Q Y Q is not block diagonal over the work configurations sigma. Stating the estimate with a free sigma as a blockwise operator inequality does not establish the global operator lower bound needed in the following Schur-complement quadratic form. One must decompose z in ran Q into its sigma components z_sigma orthogonal to Psi_sigma, apply the fibre gap blockwise to H_ch, use F(sigma)>=mu-y pointwise, and use \u003cz,Yz> >= -y||z||^2 globally."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Separate the replacement constant from the final target offset. Let beta_repl denote the sum of F096 and port constants. The active facts give |lambda_min(H_out)-(beta_repl+lambda_min(H_form))| \u003c= (m+2M)epsilon_port if only the stated two-sided port theorem is used (or the corresponding one-sided sandwich if separately justified). Define the beta appearing in the theorem as beta:=beta_repl+M chi_L, so the replacement comparison should be phrased relative to beta-M chi_L+lambda_min(H_form). Then combine this with (7), which controls lambda_min(H_form)-(M chi_L+alpha_L lambda_min(K_A+K_ZZ)). Also replace the blockwise assertion in (5) by the quadratic-form argument for z=sum_sigma z_sigma described above. With these changes the claimed error bound follows; as written it does not."
  },
  "verification_report": {
    "summary": "I checked the invocation of the three predecessor facts, the tensor-product chain compression, the off-block estimates, and the final robust replacement. The formal chain estimates are compatible with the cited statements after the announced enlargement of constants. However the last part has an additive-constant mismatch: H_form already contains the chain diagonal approximated by M chi_L + alpha_L K_ZZ, while the replacement gadgets add only their own pin/port constants. The proof defines the final beta as replacement constants plus M chi_L and also writes the replacement sandwich with beta+lambda_min(H_form). That sandwich is not what the replacement theorems yield; with the proof's stated beta it adds an extra M chi_L. Thus the displayed route does not combine with (7) to give the target inequality. I also record the unsupported one-sided upper replacement and the missing globalization of the high-block bound.",
    "critical_errors": [
      {
        "location": "Final replacement paragraph; definition of beta as M chi_L plus F096/port constants and the displayed inequality beta+lambda_min(H_form)-(m+2M)epsilon_port \u003c= lambda_min(H_out) \u003c= beta+lambda_min(H_form).",
        "issue": "Let beta_repl be the sum of the constants actually supplied by the F096 pin gadget and the one-body port gadgets. Sequential application gives lambda_min(H_out) approximated by beta_repl+lambda_min(H_form) (with the corresponding port errors). Since H_form includes the whole chains, estimate (7) compares lambda_min(H_form) with M chi_L+alpha_L lambda_min(K_A+K_ZZ). The target offset should therefore be beta=beta_repl+M chi_L, but the replacement comparison must then be written with beta-M chi_L+lambda_min(H_form). The proof instead uses beta+lambda_min(H_form). Consequently the final comparison contains lambda_min(H_form)-alpha_L lambda_min(K_A+K_ZZ) rather than lambda_min(H_form)-(M chi_L+alpha_L lambda_min(K_A+K_ZZ)); M chi_L is generally not bounded by the allowed error."
      },
      {
        "location": "Same paragraph, assertion that each one-body replacement has only lower loss, leading to the upper bound lambda_min(H_out) \u003c= beta+lambda_min(H_form) with no accumulated error.",
        "issue": "The active port fact a7dc7102a5fa4d11 supplies only the absolute bound |lambda_min(H_port+Y)-(B+lambda_min(Y+theta A+rho Z))| \u003c= epsilon. It does not grant the stronger one-sided upper bound with zero error. Composing m+2M such facts therefore requires an upper accumulated +(m+2M)epsilon_port term unless a separate stronger property of the predecessor proof is established."
      }
    ],
    "gaps": [
      {
        "location": "Inequality (5), lower-bounding the high block of H_form.",
        "issue": "Y contains X terms, so Q Y Q is not block diagonal over the work configurations sigma. Stating the estimate with a free sigma as a blockwise operator inequality does not establish the global operator lower bound needed in the following Schur-complement quadratic form. One must decompose z in ran Q into its sigma components z_sigma orthogonal to Psi_sigma, apply the fibre gap blockwise to H_ch, use F(sigma)>=mu-y pointwise, and use \u003cz,Yz> >= -y||z||^2 globally."
      }
    ]
  },
  "repair_hints": "Separate the replacement constant from the final target offset. Let beta_repl denote the sum of F096 and port constants. The active facts give |lambda_min(H_out)-(beta_repl+lambda_min(H_form))| \u003c= (m+2M)epsilon_port if only the stated two-sided port theorem is used (or the corresponding one-sided sandwich if separately justified). Define the beta appearing in the theorem as beta:=beta_repl+M chi_L, so the replacement comparison should be phrased relative to beta-M chi_L+lambda_min(H_form). Then combine this with (7), which controls lambda_min(H_form)-(M chi_L+alpha_L lambda_min(K_A+K_ZZ)). Also replace the blockwise assertion in (5) by the quadratic-form argument for z=sum_sigma z_sigma described above. With these changes the claimed error bound follows; as written it does not.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
