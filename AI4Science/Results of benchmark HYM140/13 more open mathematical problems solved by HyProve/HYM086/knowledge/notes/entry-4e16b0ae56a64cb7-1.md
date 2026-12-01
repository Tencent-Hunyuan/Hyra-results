# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-4e16b0ae56a64cb7)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement against the trusted snapshot and followed the proof in order. The cited active facts are applicable on the ranges actually used later, and the central argument is otherwise coherent. However, the written proof contains two displayed auxiliary claims with invalid parameter ranges: the point-zero spectral penalty is asserted for every a>0 although the admissible set is empty for a>D_Ω, and the cutoff-gradient convergence inequality is asserted for every 0\u003cθ\u003c1 although the factor (1-θ)^(-p) is not uniformly bounded there. These defects prevent certification under the zero-error rule.",
      "critical_errors": [
        {
          "location": "Definition (4) and the paragraph immediately after it ('For a>0 define μ_a')",
          "issue": "The proof asserts that the admissible set in (4) is nonempty and hence μ_a\u003c∞ for every a>0. This is false for a>D_Ω: no y∈Ω has d_Ω(y)≥a. At a=D_Ω the stated construction choosing y with d_Ω(y)>a also fails. The later application only needs a=α, and α\u003cρ_*\u003cD_Ω, but the auxiliary claim as written is overbroad."
        },
        {
          "location": "Proof that χ_ρ∈W_0^{1,p}(Ω), gradient convergence estimate after (15)",
          "issue": "For {θρ\u003cd_Ω\u003cρ}, ∇χ_{ρ,θ}-∇χ_ρ has size ρ^(-1) θ/(1-θ) ∇d_Ω, so its p-th integral is ρ^(-p)(θ/(1-θ))^p |{θρ\u003cd_Ω\u003cρ}|. The displayed bound by Cρ^(-p)θ^p|Ω_ρ| with C independent of θ is not valid for all 0\u003cθ\u003c1. The proof needs only θ↓0, but it must explicitly restrict θ away from 1, e.g. 0\u003cθ≤1/2, before using such a bound."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "State and prove the point-zero spectral penalty only on the needed range 0\u003ca\u003cD_Ω (or handle a=D_Ω separately by choosing a point attaining D_Ω), then apply it at a=α\u003cρ_*\u003cD_Ω. In the χ_ρ zero-trace argument, restrict the convergence parameter to a fixed small interval such as 0\u003cθ≤1/2 so that (1-θ)^(-p)≤2^p; this suffices for the limit θ↓0. After these range corrections, recheck the remaining chain, which uses only the corrected ranges."
  },
  "verification_report": {
    "summary": "I checked the statement against the trusted snapshot and followed the proof in order. The cited active facts are applicable on the ranges actually used later, and the central argument is otherwise coherent. However, the written proof contains two displayed auxiliary claims with invalid parameter ranges: the point-zero spectral penalty is asserted for every a>0 although the admissible set is empty for a>D_Ω, and the cutoff-gradient convergence inequality is asserted for every 0\u003cθ\u003c1 although the factor (1-θ)^(-p) is not uniformly bounded there. These defects prevent certification under the zero-error rule.",
    "critical_errors": [
      {
        "location": "Definition (4) and the paragraph immediately after it ('For a>0 define μ_a')",
        "issue": "The proof asserts that the admissible set in (4) is nonempty and hence μ_a\u003c∞ for every a>0. This is false for a>D_Ω: no y∈Ω has d_Ω(y)≥a. At a=D_Ω the stated construction choosing y with d_Ω(y)>a also fails. The later application only needs a=α, and α\u003cρ_*\u003cD_Ω, but the auxiliary claim as written is overbroad."
      },
      {
        "location": "Proof that χ_ρ∈W_0^{1,p}(Ω), gradient convergence estimate after (15)",
        "issue": "For {θρ\u003cd_Ω\u003cρ}, ∇χ_{ρ,θ}-∇χ_ρ has size ρ^(-1) θ/(1-θ) ∇d_Ω, so its p-th integral is ρ^(-p)(θ/(1-θ))^p |{θρ\u003cd_Ω\u003cρ}|. The displayed bound by Cρ^(-p)θ^p|Ω_ρ| with C independent of θ is not valid for all 0\u003cθ\u003c1. The proof needs only θ↓0, but it must explicitly restrict θ away from 1, e.g. 0\u003cθ≤1/2, before using such a bound."
      }
    ],
    "gaps": []
  },
  "repair_hints": "State and prove the point-zero spectral penalty only on the needed range 0\u003ca\u003cD_Ω (or handle a=D_Ω separately by choosing a point attaining D_Ω), then apply it at a=α\u003cρ_*\u003cD_Ω. In the χ_ρ zero-trace argument, restrict the convergence parameter to a fixed small interval such as 0\u003cθ≤1/2 so that (1-θ)^(-p)≤2^p; this suffices for the limit θ↓0. After these range corrections, recheck the remaining chain, which uses only the corrected ranges.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
