import Formal.Scale

namespace HYM072

theorem chain_precision_bounds (C N : ℕ) (g R : ℚ) (hN : 1 ≤ N) (hg : 0 < g)
    (hR : 1/g ≤ R) :
    let K := chainCount C N g
    let L := 11*(K:ℚ)/2
    (C:ℚ)*N^10 ≤ L ∧ (C:ℚ)*N^10*(1/g) ≤ L ∧ 16*L^3 ≤ scaleDominator C N R := by
  sorry


theorem budget_at_scale (C L m M g ε : ℝ) (hL : 0 < L) (hg : 0 < g)
    (h₁ : 1536*C*M ≤ g*L) (h₂ : 96*C*m*M ≤ g*L^2) (h₃ : 6*C*m^2*M^2 ≤ g*L^6)
    (hε : (m+2*M)*ε ≤ g/(2048*L^3)) :
    simulationError C L m M ε ≤ alpha L*g/16 := by
  sorry


theorem gap_at_scale (a b β α : ℚ) :
    let η := α*(b-a)/16
    (β+α*b-η)-(β+α*a+η) = 7*α*(b-a)/8 := by
  sorry


theorem tolerance_power_bounds (x : ℚ) :
    x ≤ (2:ℚ)^tolerancePower x ∧ (2:ℚ)^tolerancePower x ≤ max 2 (2*x) := by
  sorry


theorem chain_budget_hypotheses (C L g m M N : ℝ) (hC : 0 ≤ C) (hg : 0 < g)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hmN : m≤N) (hMN : M≤N) (hN : 1≤N) (hL : 1 ≤ L)
    (h : 1536*C*N^10*(1/g) ≤ L) :
    1536*C*M ≤ g*L ∧ 96*C*m*M ≤ g*L^2 ∧ 6*C*m^2*M^2 ≤ g*L^6 := by
  sorry

end HYM072
