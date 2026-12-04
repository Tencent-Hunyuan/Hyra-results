import Formal.Thresholds

namespace HYM072

theorem size_only_thresholds (N : ℕ) (q Γ K : ℚ) (hN : 1 ≤ N)
    (hq : 1 ≤ q) (hK : 1 ≤ K) (lo : 64*N*K ≤ Γ) (hi : Γ < 128*N*K) :
    (1/2 : ℚ) ≤ 3/4 ∧ 3/4 < completeness q Γ ∧ completeness q Γ ≤ 1 ∧
      1/(2048*K*N*q) ≤ completeness q Γ - 3/4 := by
  sorry


theorem rounded_energy_midpoint {a b t e E : ℝ}
    (ht : |t-(a+b)/2| ≤ (b-a)/256) (he : |e-E| ≤ (b-a)/32) :
    (E ≤ a → 119*(b-a)/256 ≤ t-e) ∧ (b ≤ E → t-e ≤ -119*(b-a)/256) := by
  sorry


theorem selector_separation {a b t e E σ : ℝ} {q Γ : ℚ} (hq : 1 ≤ q) (hΓ : 0 < Γ)
    (hσ : 1/2 ≤ σ) (gap : 1/(q:ℝ) ≤ b-a)
    (ht : |t-(a+b)/2| ≤ (b-a)/256) (he : |e-E| ≤ (b-a)/32) :
    (E ≤ a → (completeness q Γ : ℝ) < selectorPeak σ Γ t e) ∧
    (b ≤ E → selectorPeak σ Γ t e ≤ 3/4) := by
  sorry

end HYM072
