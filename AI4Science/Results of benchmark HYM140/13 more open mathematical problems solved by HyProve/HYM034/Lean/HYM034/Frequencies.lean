module

public import HYM034.PhysicalNormalForm
public import HYM034.Foundation.Proofs.QuadraticActionSequence

@[expose] public section

/-! A native arithmetic route to the small divisors. Quadratic irrationals
approach the multiplier with a Diophantine constant proportional to the
action. Arbitrarily high finite normal forms absorb this loss. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

theorem nearby_radii {p : Polynomial ℝ} (hp : polynomialAngle p 0 = 0)
    (hd : 0 < deriv (polynomialAngle p) 0) :
    ∃ (D : ℝ) (r ξ : ℕ → ℝ), 0 < D ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, 0 < r n ∧ actionFrequency p ((r n)^2/2) = 2*Real.pi*ξ n ∧
        DiophantineLowerBound (ξ n) (D*(r n)^2) 2 := by
  let d := deriv (polynomialAngle p) 0
  let c := (81/35 : ℝ)/d
  have hc : 0 < c := div_pos (by norm_num) hd
  let q := p.comp (Polynomial.C c * Polynomial.X)
  have hq (t : ℝ) : polynomialAngle q t = polynomialAngle p (c*t) := by
    simp [q,polynomialAngle,Polynomial.eval_comp]
  have hq0 : polynomialAngle q 0 = 0 := by simpa [hq] using hp
  have hqder : deriv (polynomialAngle q) 0 = 81/35 := by
    have hpder := (analyticAt_polynomialAngle p 0).differentiableAt.hasDerivAt
    have harg : HasDerivAt (fun t : ℝ => c*t) c 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul c
    have hh := hpder.comp_of_eq 0 harg (by simp)
    rw [show polynomialAngle q = fun t => polynomialAngle p (c*t) from funext hq]
    calc
      _ = d*c := hh.deriv
      _ = _ := by dsimp [d,c]; field_simp [hd.ne']
  obtain ⟨N,J,hJ,h⟩ := quadratic_action_sequence hq0 hqder
  let r := fun n => Real.sqrt (2*c*J n)
  let ξ := fun n => quadraticNearby rotationNumber (n+N+1)
  let D := (81/(700*Real.pi))/(2*c)
  refine ⟨D,r,ξ,by dsimp [D]; positivity,?_,?_⟩
  · have hzero : Tendsto (fun n => 2*c*J n) atTop (𝓝 0) := by simpa using hJ.const_mul (2*c)
    simpa [r] using hzero.sqrt
  · intro n
    obtain ⟨hpos,hfreq,hdio⟩ := h n
    have hr2 : (r n)^2 = 2*c*J n := Real.sq_sqrt (by positivity)
    refine ⟨Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
    · rw [hr2, actionFrequency] at ⊢
      unfold actionFrequency at hfreq
      rw [hq] at hfreq
      rw [show 2 * (2*c*J n/2) = c*(2*J n) by ring]
      exact hfreq
    · rw [hr2, show D * (2*c*J n) = (81/(700*Real.pi))*J n by dsimp [D]; field_simp]
      exact hdio

end HYM034.Weighted
