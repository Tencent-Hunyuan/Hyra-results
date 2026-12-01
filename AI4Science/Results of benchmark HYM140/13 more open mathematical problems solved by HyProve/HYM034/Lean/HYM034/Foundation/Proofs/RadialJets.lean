module

public import HYM034.Foundation.Proofs.RadialTwists
public import HYM034.Foundation.Proofs.AnalyticQuadraticRemainder
public import HYM034.Foundation.Proofs.HamiltonianHomological

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem radiusSq_isBigO : radiusSq =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) := by
  have hx := (isBigO_fst_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  have hy := (isBigO_snd_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  exact (hx.pow 2).add (hy.pow 2)

def angularField (θ : ℝ → ℝ) (z : Plane) : Plane :=
  (-θ (radiusSq z) * z.2, θ (radiusSq z) * z.1)

theorem angularField_order {θ : ℝ → ℝ} {k : ℕ}
    (ha : (fun z => θ (radiusSq z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ k)) :
    angularField θ =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (k + 1)) := by
  have hx := (isBigO_fst_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  have hy := (isBigO_snd_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  simpa only [angularField, pow_succ] using!
    ((ha.neg_left).mul hy).prod_left (ha.mul hx)

/-- The error in replacing a radial rotation by its angular vector field is
quadratic in the angle, with an additional factor of the radius. -/
theorem radialTwist_linear_remainder {θ : ℝ → ℝ} {k : ℕ} (hk : 0 < k)
    (ha : (fun z => θ (radiusSq z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ k)) :
    (fun z => radialTwist θ z - z - angularField θ z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (2 * k + 1)) := by
  have hb := ha.trans (norm_pow_isBigO_of_le hk)
  simp only [pow_one] at hb
  have ht := hb.trans_tendsto tendsto_norm_zero
  have hc : (fun z => Real.cos (θ (radiusSq z)) - 1)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (2 * k)) := by
    simpa only [Function.comp_def, pow_mul, Nat.mul_comm] using
      (cos_quadratic_remainder.comp_tendsto ht).trans (ha.norm_left.pow 2)
  have hs : (fun z => Real.sin (θ (radiusSq z)) - θ (radiusSq z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (2 * k)) := by
    simpa only [Function.comp_def, pow_mul, Nat.mul_comm] using
      (sin_quadratic_remainder.comp_tendsto ht).trans (ha.norm_left.pow 2)
  have hx := (isBigO_fst_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  have hy := (isBigO_snd_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  convert! ((hc.mul hx).sub (hs.mul hy)).prod_left
    ((hs.mul hx).add (hc.mul hy)) using 1
  · funext z
    apply Prod.ext <;> simp [radialTwist, angularField] <;> ring

theorem radialTwist_order {θ : ℝ → ℝ} {k : ℕ} (hk : 0 < k)
    (ha : (fun z => θ (radiusSq z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ k)) :
    (fun z => radialTwist θ z - z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (k + 1)) := by
  have he := (radialTwist_linear_remainder hk ha).trans
    (norm_pow_isBigO_of_le (by omega : k + 1 ≤ 2 * k + 1))
  convert he.add (angularField_order ha) using 1
  funext z
  abel

def radialMonomial (a : ℝ) (k : ℕ) (z : Plane) : ℝ := a * radiusSq z ^ (k + 1)

def radialAngle (a : ℝ) (k : ℕ) (r : ℝ) : ℝ := -(2 * a * (k + 1)) * r ^ k

theorem hamiltonianField_radialMonomial (a : ℝ) (k : ℕ) :
    hamiltonianField (radialMonomial a k) = angularField (radialAngle a k) := by
  funext z
  have hd := ((hasFDerivAt_radiusSq z).pow (k + 1)).const_mul a
  have hd' : fderiv ℝ (radialMonomial a k) z =
      a • (((k + 1) • radiusSq z ^ k) • dRadiusSq z) := by
    simpa only [radialMonomial, Nat.add_sub_cancel] using! hd.fderiv
  apply Prod.ext <;>
    simp [hamiltonianField, angularField, radialAngle, hd', dRadiusSq, fstL, sndL,
      nsmul_eq_mul] <;> ring

theorem radialAngle_order (a : ℝ) (k : ℕ) :
    (fun z => radialAngle a k (radiusSq z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (2 * k)) := by
  simpa only [radialAngle, pow_mul] using
    (radiusSq_isBigO.pow k).const_mul_left (-(2 * a * (k + 1)))

/-- The exact, rotation-equivariant symplectic map realizes the Hamiltonian
monomial. Its analytic remainder is valid on a neighborhood, not only formally. -/
theorem radialMonomial_realization (a : ℝ) {k : ℕ} (hk : 0 < k) :
    (fun z => radialTwist (radialAngle a k) z - z -
      hamiltonianField (radialMonomial a k) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (2 * k + 2)) := by
  rw [hamiltonianField_radialMonomial]
  exact (radialTwist_linear_remainder (by omega : 0 < 2 * k)
    (radialAngle_order a k)).trans (norm_pow_isBigO_of_le (by omega))

end HYM034.Foundation.Construction
