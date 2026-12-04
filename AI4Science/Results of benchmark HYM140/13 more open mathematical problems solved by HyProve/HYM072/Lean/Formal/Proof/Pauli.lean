import Formal.Pauli
import Mathlib.Tactic
namespace HYM072
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

private theorem x_entry (u : Fin n) (i j : Config n) :
    pauliX u i j = if flipBit u i = j then 1 else 0 := by
  simp [pauliX, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    flipPerm, eq_comm]

theorem x_square (u : Fin n) : pauliX u * pauliX u = 1 := by
  have h : flipPerm u * flipPerm u = 1 := by
    exact Equiv.ext ((flipPerm u).left_inv)
  simp [pauliX, ← Matrix.permMatrix_mul, h]

theorem z_square (u : Fin n) : pauliZ u * pauliZ u = 1 := by
  rw [pauliZ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  cases h : x u <;> simp [zSign, h]

theorem xz_anticommute (u : Fin n) :
    pauliX u * pauliZ u = -(pauliZ u * pauliX u) := by
  ext i j
  simp only [pauliZ, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul, x_entry]
  split_ifs with h
  · subst j
    cases h : i u <;> simp [zSign, flipBit, h]
  · simp

theorem a_square (u : Fin n) : localA u * localA u = (25/16 : ℂ) • 1 := by
  simp only [localA, add_mul, mul_add, neg_mul, mul_neg, neg_neg, Matrix.mul_smul,
    Matrix.smul_mul, x_square, z_square, xz_anticommute, smul_neg, smul_smul]
  module

theorem a_hermitian (u : Fin n) : (localA u).IsHermitian := by
  have hinv : (flipPerm u)⁻¹ = flipPerm u := rfl
  unfold Matrix.IsHermitian localA
  simp [pauliX, pauliZ, hinv, zSign]
  intro i
  split <;> simp

theorem a_norm (u : Fin n) : ‖localA u‖ = 5/4 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (localA u)
  rw [(a_hermitian u).eq, a_square, norm_smul, norm_one] at h
  norm_num at h
  nlinarith [norm_nonneg (localA u)]

theorem zz_norm (u v : Fin n) : ‖localZZ u v‖ = 1 := by
  rw [localZZ, Matrix.l2_opNorm_diagonal]
  have h (x : Config n) : ‖zSign u x * zSign v x‖ = 1 := by
    cases a : x u <;> cases b : x v <;> simp [zSign, a, b]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun x => (h x).le
  · exact (h (fun _ => false)).ge.trans (norm_le_pi_norm (fun x => zSign u x * zSign v x) _)

end HYM072
