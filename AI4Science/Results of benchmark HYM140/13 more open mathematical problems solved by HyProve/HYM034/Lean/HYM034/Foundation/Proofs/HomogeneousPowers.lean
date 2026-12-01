module

public import HYM034.Foundation.Proofs.CanonicalProducts
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Finset

namespace HYM034.Foundation.Construction

/-- Every homogeneous binary form is a linear combination of powers of
explicit real linear forms. The degree and all coefficients are arbitrary. -/
theorem homogeneous_binary_power_basis (N : ℕ) (a : Fin (N + 1) → ℝ) :
    ∃ b : Fin (N + 1) → ℝ, ∀ x y : ℝ,
      (∑ j : Fin (N + 1), a j * x ^ (j : ℕ) * y ^ (N - j)) =
        ∑ i : Fin (N + 1), b i * ((i : ℝ) * x + y) ^ N := by
  let v : Fin (N + 1) → ℝ := fun i => (i : ℕ)
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    change ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) at hij
    exact_mod_cast hij
  have hd : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hdt : (Matrix.vandermonde v).transpose.det ≠ 0 := by
    rwa [Matrix.det_transpose]
  have hu : IsUnit (Matrix.vandermonde v).transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdt)
  obtain ⟨b, hb⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu)
    (fun j : Fin (N + 1) => a j / (N.choose j : ℝ))
  have hcoeff (j : Fin (N + 1)) :
      (∑ i : Fin (N + 1), b i * (i : ℝ) ^ (j : ℕ)) * (N.choose j : ℝ) = a j := by
    have hj : (N.choose (j : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
    have hh := congrFun hb j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply, v] at hh
    simpa only [mul_comm] using (eq_div_iff hj).mp hh
  refine ⟨b, ?_⟩
  intro x y
  have hexpand (i : Fin (N + 1)) :
      ((i : ℝ) * x + y) ^ N =
        ∑ j : Fin (N + 1), (i : ℝ) ^ (j : ℕ) * x ^ (j : ℕ) *
          y ^ (N - j) * (N.choose j : ℝ) := by
    rw [add_pow, ← Fin.sum_univ_eq_sum_range]
    simp only [mul_pow, mul_assoc]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    a j * x ^ (j : ℕ) * y ^ (N - j) =
        ((∑ i : Fin (N + 1), b i * (i : ℝ) ^ (j : ℕ)) * (N.choose j : ℝ)) *
          x ^ (j : ℕ) * y ^ (N - j) := by rw [hcoeff]
    _ = ∑ i : Fin (N + 1), b i *
        ((i : ℝ) ^ (j : ℕ) * x ^ (j : ℕ) * y ^ (N - j) * (N.choose j : ℝ)) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

end HYM034.Foundation.Construction
