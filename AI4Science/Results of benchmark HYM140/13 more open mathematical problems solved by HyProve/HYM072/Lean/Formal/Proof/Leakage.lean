import Formal.Leakage
import Formal.Proof.Controlled
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped Kronecker Matrix.Norms.L2Operator

theorem leakage_gram {W I : Type*} [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I]
    (U : Matrix I W ℂ) (X : Matrix I I ℂ) (hu : Uᴴ*U=1) (hx : Xᴴ*X=1) :
    (outsideStep U X)ᴴ * outsideStep U X = 1-(Uᴴ*X*U)ᴴ*(Uᴴ*X*U) := by
  let P := U*Uᴴ
  have pp : P*P=P := by
    dsimp only [P]
    rw [Matrix.mul_assoc U Uᴴ _,← Matrix.mul_assoc Uᴴ U Uᴴ,hu,Matrix.one_mul]
  have hp : Pᴴ=P := by simp [P,conjTranspose_mul]
  have qq : (1-P)*(1-P)=1-P := by simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,pp]; abel
  have qself : (1-P)ᴴ=1-P := by rw [conjTranspose_sub,conjTranspose_one,hp]
  change (((1-P)*X*U)ᴴ)*((1-P)*X*U) = _
  rw [conjTranspose_mul,conjTranspose_mul,qself]
  calc
    _ = Uᴴ*Xᴴ*((1-P)*(1-P))*X*U := by simp [Matrix.mul_assoc]
    _ = Uᴴ*Xᴴ*X*U-Uᴴ*Xᴴ*P*X*U := by rw [qq]; simp [Matrix.mul_sub,Matrix.sub_mul]
    _ = _ := by
      simp only [P,conjTranspose_mul,conjTranspose_conjTranspose]
      congr 1
      · rw [Matrix.mul_assoc Uᴴ Xᴴ X,hx,Matrix.mul_one,hu]
      · simp [Matrix.mul_assoc]

theorem compressed_flip_leakage {n M : ℕ} (u : Fin n) (v : Config n → Fin M → Mediator)
    (L : ℝ) (hL : 100 ≤ L) (s : Finset (Fin M))
    (unit : ∀ x i, ‖v x i‖ = 1) (near : ∀ x i, ‖v x i-basis00‖ ≤ 24/L)
    (same : ∀ x i, i ∉ s → v x i = v (flipBit u x) i) :
    let U := fibreIsometry fun x => ofLp (mediatorProduct (v x))
    let X := pauliX u ⊗ₖ (1 : Matrix (Fin M → Fin 4) (Fin M → Fin 4) ℂ)
    ‖outsideStep U X‖ ≤ 48*s.card/L := by
  let U := fibreIsometry fun x => ofLp (mediatorProduct (v x))
  let X := pauliX u ⊗ₖ (1 : Matrix (Fin M → Fin 4) (Fin M → Fin 4) ℂ)
  let f := fun y => inner ℝ (mediatorProduct (v (flipBit u y))) (mediatorProduct (v y))
  have hu : Uᴴ*U=1 := fibre_isometry_columns _ fun x => mediator_product_unit _ (unit x)
  have xx : (pauliX u)ᴴ = pauliX u := by
    have hi : (flipPerm u)⁻¹ = flipPerm u := rfl
    simp [pauliX,hi]
  have hx : Xᴴ*X=1 := by simp [X,conjTranspose_kronecker,←mul_kronecker_mul,xx,x_square]
  have hc : Uᴴ*X*U = pauliX u * diagonal (fun y => (f y:ℂ)) := by
    ext x y
    rw [mul_diagonal,fibre_compression]
    have xentry : pauliX u x y = if flipBit u x=y then 1 else 0 := by
      simp [pauliX, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,flipPerm,eq_comm]
    rw [xentry]; split_ifs with eq
    · have hh : flipBit u y=x := eq ▸ (flipPerm u).left_inv x
      simp [f,hh]
    · simp
  have gram : (outsideStep U X)ᴴ*outsideStep U X = diagonal (fun y => ((1-(f y)^2 : ℝ):ℂ)) := by
    rw [leakage_gram U X hu hx,hc,conjTranspose_mul,xx]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (pauliX u) (pauliX u),x_square,Matrix.one_mul,
      diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one,diagonal_sub]
    congr 1; funext y; simp [pow_two]
  have h := l2_opNorm_conjTranspose_mul_self (outsideStep U X)
  rw [gram,l2_opNorm_diagonal] at h
  have hab y : 0 ≤ 1-f y ∧ 1-f y ≤ 1152*s.card/L^2 := by
    have hf := mediator_product_leakage L hL s (v y) (v (flipBit u y))
      (unit y) (unit _) (near y) (near _) (same y)
    change 0≤1-inner ℝ _ _ ∧ 1-inner ℝ _ _ ≤ _
    rw [real_inner_comm (mediatorProduct (v y)) (mediatorProduct (v (flipBit u y)))]
    exact ⟨hf.1,hf.2.1⟩
  have hn y : |f y| ≤ 1 := by
    simpa [f,mediator_product_unit _ (unit _)] using
      abs_real_inner_le_norm (mediatorProduct (v (flipBit u y))) (mediatorProduct (v y))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [sq,← h]
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro y
  have hsq : 0 ≤ 1-(f y)^2 := by
    nlinarith [sq_abs (f y),pow_le_pow_left₀ (abs_nonneg _) (hn y) 2]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hsq]
  have hh := (hab y).2
  have hs : (s.card:ℝ) ≤ (s.card:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2≠0) s.card
  calc
    _ ≤ 2*(1-f y) := by nlinarith [sq_nonneg (1-f y)]
    _ ≤ 2*(1152*s.card/L^2) := by linarith
    _ ≤ _ := by rw [div_pow, mul_div_assoc',div_le_div_iff_of_pos_right (by positivity)]; nlinarith
end HYM072
