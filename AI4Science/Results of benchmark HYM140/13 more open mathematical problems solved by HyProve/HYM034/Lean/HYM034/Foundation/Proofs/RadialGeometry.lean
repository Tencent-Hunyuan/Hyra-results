module

public import HYM034.Foundation.Proofs.PlaneRotations

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def radiusSq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem radiusSq_nonneg (z : Plane) : 0 ≤ radiusSq z := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem planeRotationL_apply (w : ℂ) (z : Plane) :
    planeRotationL w z =
      (w.re * z.1 - w.im * z.2, w.re * z.2 + w.im * z.1) := by
  apply Complex.equivRealProdCLM.symm.injective
  rw [planeRotationL_complex]
  simp only [Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp

theorem radiusSq_rotation (w : ℂ) (hw : w * star w = 1) (z : Plane) :
    radiusSq (planeRotationL w z) = radiusSq z := by
  have h := congrArg Complex.re hw
  have h' : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add, Complex.one_re, pow_two] using h
  rw [planeRotationL_apply]
  dsimp [radiusSq]
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * h'

theorem plane_polar_decomposition (z : Plane) :
    ∃ (r : ℝ) (w : ℂ), 0 ≤ r ∧ r ^ 2 = radiusSq z ∧
      w * star w = 1 ∧ planeRotationL w (r, 0) = z := by
  let r := Real.sqrt (radiusSq z)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = radiusSq z := Real.sq_sqrt (radiusSq_nonneg z)
  by_cases hzero : r = 0
  · have hz : z = 0 := by
      apply Prod.ext <;> dsimp [radiusSq] at hr2 ⊢ <;>
        nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    refine ⟨r, 1, hr, hr2, by simp, ?_⟩
    simp [planeRotationL_one, hzero, hz]
  · let w : ℂ := ⟨z.1 / r, z.2 / r⟩
    refine ⟨r, w, hr, hr2, ?_, ?_⟩
    · apply Complex.ext
      · simp only [w, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.one_re]
        field_simp
        dsimp [radiusSq] at hr2
        nlinarith
      · simp [w, Complex.mul_im]
        ring
    · rw [planeRotationL_apply]
      apply Prod.ext <;> simp [w, hzero]

/-- Rotation invariance and real homogeneity force an even homogeneous scalar
to be a power of the Euclidean squared radius. -/
theorem rotation_invariant_even_homogeneous {Q : Plane → ℝ} {k : ℕ}
    (hhom : ∀ (t : ℝ) z, Q (t • z) = t ^ (2 * k) * Q z)
    (hrot : ∀ (w : ℂ), w * star w = 1 → ∀ z, Q (planeRotationL w z) = Q z)
    (z : Plane) : Q z = Q (1, 0) * radiusSq z ^ k := by
  obtain ⟨r, w, _, hr2, hw, hz⟩ := plane_polar_decomposition z
  have hh := hhom r (1, 0)
  have he : r • ((1, 0) : Plane) = (r, 0) := by simp
  rw [he] at hh
  calc
    Q z = Q (r, 0) := by rw [← hz, hrot w hw]
    _ = r ^ (2 * k) * Q (1, 0) := hh
    _ = Q (1, 0) * radiusSq z ^ k := by rw [pow_mul, hr2, mul_comm]

/-- An odd homogeneous scalar invariant under rotations vanishes. -/
theorem rotation_invariant_odd_homogeneous {Q : Plane → ℝ} {N : ℕ}
    (hodd : Odd N)
    (hhom : ∀ (t : ℝ) z, Q (t • z) = t ^ N * Q z)
    (hrot : ∀ (w : ℂ), w * star w = 1 → ∀ z, Q (planeRotationL w z) = Q z) :
    Q = 0 := by
  funext z
  have h₁ := hrot (-1) (by simp) z
  have h₂ := hhom (-1) z
  simp only [planeRotationL_apply] at h₁
  simp at h₁
  simp only [neg_one_smul, hodd.neg_one_pow, neg_one_mul] at h₂
  change Q z = 0
  have hz : ((-z.1, -z.2) : Plane) = -z := rfl
  rw [hz] at h₁
  linarith

end HYM034.Foundation.Construction
