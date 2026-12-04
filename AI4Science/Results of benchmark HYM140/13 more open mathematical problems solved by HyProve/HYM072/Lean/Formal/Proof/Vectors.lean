import Formal.Vectors
import Formal.Proof.Fibre
import Mathlib.Tactic
namespace HYM072
open Matrix NormedSpace WithLp

theorem unique_minimum_with_first_one (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    let A := rawFibre L (bitValue p) (bitValue r)
    ∃! v : Fin 4 → ℝ, v 0 = 1 ∧ A *ᵥ v = realMinimum A • v := by
  let A := rawFibre L (bitValue p) (bitValue r)
  obtain ⟨v,hv,hev,_,_⟩ := fibre_minimum_vector L hL p r
  refine ⟨v, ⟨hv,hev⟩, ?_⟩
  rintro w ⟨hw,hew⟩
  by_contra hn
  have hz : w-v ≠ 0 := sub_ne_zero.mpr hn
  have he : A *ᵥ (w-v) = realMinimum A • (w-v) := by rw [Matrix.mulVec_sub, hew, hev, smul_sub]
  have hE : realMinimum A ≤ -L+9 := by
    apply (realMin_le_diag A 0).trans
    cases p <;> cases r <;> norm_num [A,rawFibre,bitValue] <;> linarith
  have nz := (low_eigenvector_concentrates L _ hL hE p r (w-v) hz he).1
  exact nz (by simp [hw,hv])

theorem normalise_distance (x y : Mediator) (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖normalize x-y‖ ≤ 2*‖x-y‖ := by
  have hn := norm_normalize hx
  have hd : ‖normalize x-x‖ = |1-‖x‖| := by
    conv_lhs => rhs; rhs; rw [← norm_smul_normalize x]
    conv_lhs => rhs; lhs; rw [← one_smul ℝ (normalize x)]
    rw [← sub_smul, norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hb := abs_norm_sub_norm_le x y
  rw [hy, abs_sub_comm] at hb
  have ht := dist_triangle (normalize x) x y
  simp only [dist_eq_norm] at ht
  linarith

theorem fibre_unit_vector (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    let A := rawFibre L (bitValue p) (bitValue r)
    ∃ v : Mediator, ‖v‖ = 1 ∧ 0 < v 0 ∧ A *ᵥ ofLp v = realMinimum A • ofLp v ∧
      ‖v - basis00‖ ≤ 24/L := by
  let A := rawFibre L (bitValue p) (bitValue r)
  obtain ⟨u,h0,he,_,ht⟩ := fibre_minimum_vector L hL p r
  let x : Mediator := toLp 2 u
  have x0 : x 0 = 1 := h0
  have nz : x ≠ 0 := by intro h; simp [h] at x0
  have pos := norm_pos_iff.mpr nz
  have bound (i : Fin 4) : |(x-basis00) i| ≤ 6/L := by
    by_cases h : i=0
    · subst i; simp [basis00, x0]; positivity
    · simpa [x,basis00, PiLp.single_apply, h] using ht i h
  have sqnorm := (x-basis00).real_norm_sq_eq
  have hs : ‖x-basis00‖^2 ≤ 4*(6/L)^2 := by
    rw [sqnorm]
    calc
      _ ≤ ∑ _i : Fin 4, (6/L)^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bound i) _
      _ = _ := by simp
  have hx : ‖x-basis00‖ ≤ 12/L := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hs.trans_eq (by ring)
  use normalize x
  refine ⟨norm_normalize nz, ?_, ?_, ?_⟩
  · change 0 < ‖x‖⁻¹ * x 0
    rw [x0,mul_one]; positivity
  · change A *ᵥ (‖x‖⁻¹ • u) = _ • (‖x‖⁻¹ • u)
    rw [Matrix.mulVec_smul,he,smul_comm]
  · exact (normalise_distance x basis00 nz (by simp [basis00])).trans ((mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

/-- The overlap and leakage estimates in Lemma 3.5, valid for any pair of
    normalized fibre representatives with the distance bound above. -/
theorem fibre_overlap_leakage (L : ℝ) (hL : 100 ≤ L) (x y : Mediator)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (dx : ‖x-basis00‖ ≤ 24/L) (dy : ‖y-basis00‖ ≤ 24/L) :
    0 ≤ 1-inner ℝ x y ∧ 1-inner ℝ x y ≤ 1152/L^2 ∧
      ‖(Submodule.span ℝ {y})ᗮ.starProjection x‖ ≤ 48/L := by
  have ht := dist_triangle x basis00 y
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev basis00 y] at ht
  have hdist : ‖x-y‖ ≤ 48/L := ht.trans ((add_le_add dx dy).trans_eq (by ring))
  have hnorm := norm_sub_sq_real x y
  rw [hx,hy] at hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  constructor
  · nlinarith [sq_nonneg ‖x-y‖]
  constructor
  · have ht : ‖x-y‖^2 ≤ 2*(1152/L^2) := hsq.trans_eq (by ring)
    linarith
  · have hproj := (Submodule.span ℝ {y})ᗮ.norm_starProjection_apply_le (x-y)
    rw [map_sub, Submodule.starProjection_orthogonalComplement_singleton_eq_zero, sub_zero] at hproj
    exact hproj.trans hdist

end HYM072
