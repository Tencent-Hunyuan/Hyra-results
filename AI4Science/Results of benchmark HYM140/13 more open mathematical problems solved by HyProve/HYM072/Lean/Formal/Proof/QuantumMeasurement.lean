import Formal.QuantumMeasurement
import Formal.Proof.Selector
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {W C : Type} [Fintype W] [Nonempty W] [DecidableEq W] [Fintype C] [Nonempty C] [DecidableEq C]

theorem measured_acceptance_operator (p : Bool × (W×C)→Bool × (W×C)) :
    (plusAmplitudes p)ᴴ * plusAmplitudes p=programAcceptance p := by
  let B (c : C) : Matrix (W×C) W ℂ := fun z x => if z=(p (false,x,c)).2 then 1 else 0
  let v := (Real.sqrt (2*(Fintype.card C:ℝ)))⁻¹
  have pair (c d : C) (x y : W) :
      ((B d)ᴴ * B c) x y=(if (p (false,y,c)).2=(p (false,x,d)).2 then (1:ℂ) else 0) := by
    change (∑ z : W×C, star ((B d) z x)*B c z y)=_
    rw [Finset.sum_eq_single (p (false,x,d)).2]
    · simp [B,eq_comm]
    · intro z _ hz; simp [B,hz]
    · simp
  have norm : v*v=(2*(Fintype.card C:ℝ))⁻¹ := by
    rw [show v*v=((Real.sqrt (2*(Fintype.card C:ℝ)))^2)⁻¹ by simp [v,pow_two],Real.sq_sqrt (by positivity)]
  change (v • ∑ c,B c)ᴴ * (v • ∑ c,B c)=_
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,norm,conjTranspose_sum,Matrix.mul_sum]
  ext x y
  simp only [Matrix.sum_mul,Matrix.smul_apply,Matrix.sum_apply,pair]
  simp only [programAcceptance,acceptanceEntry,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_sum,
    apply_ite (fun a : ℚ => (a:ℂ)),Rat.cast_one,Rat.cast_zero,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

theorem verifier_peak_attained (p : Bool × (W×C)→Bool × (W×C)) :
    let A := programAcceptance p
    (∀ x : EuclideanSpace ℂ W, x≠0 → (toEuclideanCLM (𝕜:=ℂ) A).rayleighQuotient x≤matrixPeak A) ∧
    ∃ x : EuclideanSpace ℂ W, ‖x‖=1 ∧ (toEuclideanCLM (𝕜:=ℂ) A).rayleighQuotient x=matrixPeak A := by
  let A := programAcceptance p
  have ha : A.IsHermitian := by
    rw [show A=(plusAmplitudes p)ᴴ * plusAmplitudes p from (measured_acceptance_operator p).symm]
    exact isHermitian_conjTranspose_mul_self _
  have upper (x : EuclideanSpace ℂ W) (hx : x≠0) :
      (toEuclideanCLM (𝕜:=ℂ) A).rayleighQuotient x≤matrixPeak A := by
    have g := ground_le_test (-(toEuclideanCLM (𝕜:=ℂ) A)) x hx
    simpa [matrixPeak,matrixGround,ContinuousLinearMap.rayleighQuotient_neg_apply] using neg_le_neg g
  refine ⟨upper,?_⟩
  obtain ⟨i,hi⟩ := ha.spectrum_real_eq_range_eigenvalues ▸ (matrixPeak_isGreatest A ha).1
  let x := ha.eigenvectorBasis i
  have unit : ‖x‖=1 := ha.eigenvectorBasis.orthonormal.norm_eq_one i
  have ev : toEuclideanCLM (𝕜:=ℂ) A x=(matrixPeak A:ℂ) • x := by
    apply WithLp.ofLp_injective
    simpa [x,← hi] using ha.mulVec_eigenvectorBasis i
  refine ⟨x,unit,?_⟩
  change (toEuclideanCLM (𝕜:=ℂ) A).rayleighQuotient x=matrixPeak A
  simp only [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,ev,unit,
    inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp
end HYM072
