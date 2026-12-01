module

public import HYM034.Foundation.Proofs.QuadraticFrequencies
public import HYM034.Foundation.Proofs.ActionFrequency

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology

namespace HYM034.Foundation.Construction

/-- A separately controlled choice of frequencies, not the rational-shift
family in the manuscript. Its Diophantine constant is proportional to the
action. Using it in a complete proof requires KAM estimates uniform with this
explicit degeneration; no such iteration is assumed here. -/
theorem quadratic_action_sequence {p : Polynomial ℝ}
    (h0 : polynomialAngle p 0 = 0)
    (ht : deriv (polynomialAngle p) 0 = 81 / 35) :
    ∃ (N : ℕ) (J : ℕ → ℝ), Tendsto J atTop (𝓝 0) ∧
      ∀ n : ℕ, 0 < J n ∧
        actionFrequency p (J n) = 2 * Real.pi * quadraticNearby rotationNumber (n + N + 1) ∧
        DiophantineLowerBound (quadraticNearby rotationNumber (n + N + 1))
          ((81 / (700 * Real.pi)) * J n) 2 := by
  obtain ⟨δ, hδ, hpre⟩ := actionFrequency_small_positive_preimages h0 ht
  let step : ℕ → ℝ := fun n =>
    (2 * Real.pi) * (quadraticNearby rotationNumber (n + 1) - rotationNumber)
  have hs : Tendsto step atTop (𝓝 0) := by
    simpa only [step, sub_self, mul_zero] using
      ((quadraticNearby_tendsto rotationNumber).sub_const rotationNumber).const_mul (2 * Real.pi)
  have hsmall : ∀ᶠ n in atTop, step n < (81 / 35 : ℝ) * δ :=
    hs.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  have hex : ∀ n : ℕ, ∃ J : ℝ,
      J ∈ Ioo 0 δ ∧ actionFrequency p J = multiplier.arg + step (n + N) ∧
        (81 / 35) * J ≤ step (n + N) ∧ step (n + N) ≤ (243 / 35) * J := by
    intro n
    have hp : 0 < step (n + N) := by
      apply mul_pos (by positivity)
      exact sub_pos.mpr (quadraticNearby_gt rotationNumber (by omega))
    exact (hpre (step (n + N)) hp (hN _ (by omega))).exists
  choose J hJ using hex
  refine ⟨N, J, ?_, ?_⟩
  · have hs' : Tendsto (fun n => (35 / 81 : ℝ) * step (n + N)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using!
        (hs.comp (tendsto_add_atTop_nat N)).const_mul (35 / 81 : ℝ)
    exact squeeze_zero (fun n => (hJ n).1.1.le)
      (fun n => by nlinarith [(hJ n).2.2.1]) hs'
  · intro n
    refine ⟨(hJ n).1.1, ?_, ?_⟩
    · have hr : 2 * Real.pi * rotationNumber = multiplier.arg := by
        unfold rotationNumber
        field_simp
      rw [(hJ n).2.1, ← hr]
      dsimp [step]
      ring
    · have hscale := mul_le_mul_of_nonneg_left (hJ n).2.2.1
        (show 0 ≤ 1 / (20 * Real.pi) by positivity)
      dsimp only [step] at hscale
      have hgamma : (81 / (700 * Real.pi)) * J n ≤
          (quadraticNearby rotationNumber (n + N + 1) - rotationNumber) / 10 := by
        convert hscale using 1 <;> field_simp <;> ring
      intro a q hq
      exact hgamma.trans (quadraticNearby_diophantine rotationNumber (by omega) a q hq)

end HYM034.Foundation.Construction
