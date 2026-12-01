module

public import HYM034.Foundation.Proofs.RadialJets
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def polynomialAngle (p : Polynomial ℝ) (r : ℝ) : ℝ := Polynomial.eval r p

theorem analyticAt_polynomialAngle (p : Polynomial ℝ) (r : ℝ) :
    AnalyticAt ℝ (polynomialAngle p) r :=
  (AnalyticOnNhd.eval_polynomial p) r (Set.mem_univ r)

theorem polynomialAngle_add (p q : Polynomial ℝ) :
    polynomialAngle (p + q) = fun r => polynomialAngle p r + polynomialAngle q r := by
  funext r
  simp only [polynomialAngle, Polynomial.eval_add]

@[simp] theorem polynomialAngle_zero : polynomialAngle 0 = 0 := by
  funext r
  simp [polynomialAngle]

/-- Every rotation-invariant homogeneous Hamiltonian of degree at least three
has an exact radial canonical realization with polynomial angle. -/
theorem radial_homogeneous_realization {Q : Plane → ℝ} {n : ℕ}
    (hhom : ∀ (t : ℝ) z, Q (t • z) = t ^ (n + 3) * Q z)
    (hrot : ∀ (w : ℂ), w * star w = 1 → ∀ z, Q (planeRotationL w z) = Q z) :
    ∃ p : Polynomial ℝ, polynomialAngle p 0 = 0 ∧
      ((fun z => radialTwist (polynomialAngle p) z - z - hamiltonianField Q z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (n + 3)
  · have hm0 : m ≠ 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hk : 0 < k := by omega
    let a := Q (1, 0)
    have hQ : Q = radialMonomial a k := by
      funext z
      exact rotation_invariant_even_homogeneous (by simpa only [hm] using hhom) hrot z
    let p : Polynomial ℝ := Polynomial.C (-(2 * a * (k + 1))) * Polynomial.X ^ k
    have hp : polynomialAngle p = radialAngle a k := by
      funext r
      simp [polynomialAngle, p, radialAngle]
    refine ⟨p, ?_, ?_⟩
    · rw [hp]
      simp [radialAngle, zero_pow (Nat.ne_of_gt hk)]
    · rw [hp, hQ]
      simpa only [show n + 3 = 2 * k + 2 by omega] using radialMonomial_realization a hk
  · have hodd : Odd (n + 3) := ⟨m, by omega⟩
    have hQ := rotation_invariant_odd_homogeneous hodd hhom hrot
    refine ⟨0, by simp, ?_⟩
    simpa [polynomialAngle, radialTwist, hQ, hamiltonianField] using!
      (isBigO_zero (fun z : Plane => ‖z‖ ^ (n + 3)) (𝓝 (0 : Plane)) :
        (fun _ : Plane => (0 : Plane)) =O[𝓝 0] (fun z => ‖z‖ ^ (n + 3)))

end HYM034.Foundation.Construction
