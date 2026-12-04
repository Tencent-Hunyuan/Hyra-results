import Formal.Controlled
import Formal.Proof.FibreProduct
import Formal.Proof.Pauli
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped Kronecker Matrix.Norms.L2Operator
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem fibre_compression (v : W → I → ℝ) (A : Matrix W W ℂ) (x y : W) :
    ( (fibreIsometry v)ᴴ * (A ⊗ₖ (1 : Matrix I I ℂ)) * fibreIsometry v) x y =
      A x y * ((inner ℝ (toLp 2 (v x)) (toLp 2 (v y)) : ℝ) : ℂ) := by
  have conj (i : I) (z : W) : (starRingEnd ℂ) (if z=x then (v x i:ℂ) else 0) =
      if z=x then (v x i:ℂ) else 0 := by split_ifs <;> simp
  simp only [Matrix.mul_apply,conjTranspose_apply,kronecker_apply,one_apply,fibreIsometry,
    Fintype.sum_prod_type, conj]
  simp [Finset.sum_mul,ite_mul,mul_ite,PiLp.inner_apply,RCLike.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [conj i,ite_mul,mul_comm,mul_left_comm]

theorem fibre_isometry_columns (v : W → I → ℝ) (hv : ∀ x, ‖toLp 2 (v x)‖ = 1) :
    (fibreIsometry v)ᴴ * fibreIsometry v = 1 := by
  ext x y
  have eq := fibre_compression v (1 : Matrix W W ℂ) x y
  rw [one_kronecker_one,Matrix.mul_one] at eq
  rw [eq,one_apply]
  by_cases he : x=y
  · subst y; simp [real_inner_self_eq_norm_sq,hv]
  · simp [he]

theorem weighted_flip_norm {n : ℕ} (u : Fin n) (f : Config n → ℂ) :
    ‖diagonal f * pauliX u‖ = ‖f‖ := by
  have hx : (pauliX u)ᴴ = pauliX u := by
    have hi : (flipPerm u)⁻¹ = flipPerm u := rfl
    simp [pauliX,hi]
  have xx := x_square u
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (pauliX u)
  rw [hx,xx,norm_one] at h
  have one : ‖pauliX u‖=1 := by nlinarith [norm_nonneg (pauliX u)]
  apply le_antisymm
  · simpa [one,l2_opNorm_diagonal] using Matrix.l2_opNorm_mul (diagonal f) (pauliX u)
  · have hb := Matrix.l2_opNorm_mul (diagonal f * pauliX u) (pauliX u)
    simpa [Matrix.mul_assoc,xx,one,l2_opNorm_diagonal] using hb

theorem compressed_flip_difference {n M : ℕ} (u : Fin n) (v : Config n → Fin M → Mediator)
    (L : ℝ) (hL : 100 ≤ L) (s : Finset (Fin M))
    (unit : ∀ x i, ‖v x i‖ = 1) (near : ∀ x i, ‖v x i-basis00‖ ≤ 24/L)
    (same : ∀ x i, i ∉ s → v x i = v (flipBit u x) i) :
    let V := fibreIsometry fun x => ofLp (mediatorProduct (v x))
    ‖Vᴴ * (pauliX u ⊗ₖ (1 : Matrix (Fin M → Fin 4) (Fin M → Fin 4) ℂ)) * V - pauliX u‖
      ≤ 1152*s.card/L^2 := by
  let V := fibreIsometry fun x => ofLp (mediatorProduct (v x))
  let r := fun x => inner ℝ (mediatorProduct (v x)) (mediatorProduct (v (flipBit u x)))
  let f := fun x => ((r x-1 : ℝ) : ℂ)
  have fx : Vᴴ * (pauliX u ⊗ₖ (1 : Matrix (Fin M → Fin 4) (Fin M → Fin 4) ℂ)) * V - pauliX u =
      diagonal f * pauliX u := by
    ext x y
    simp only [V,Matrix.sub_apply,fibre_compression,diagonal_mul]
    have hx : pauliX u x y = if flipBit u x=y then 1 else 0 := by
      simp [pauliX, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,flipPerm,eq_comm]
    rw [hx]; split_ifs with e
    · subst y; simp [f,r]
    · simp
  dsimp only
  rw [fx,weighted_flip_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  have h := mediator_product_leakage L hL s (v x) (v (flipBit u x))
    (unit x) (unit _) (near x) (near _) (same x)
  change ‖((r x-1:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h.1]
  exact h.2.1
end HYM072
