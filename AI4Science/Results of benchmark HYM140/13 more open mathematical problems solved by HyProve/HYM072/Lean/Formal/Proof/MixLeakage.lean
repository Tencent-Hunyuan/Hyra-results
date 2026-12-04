import Formal.MixLeakage
import Formal.Proof.MixGraph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {W : Type*} [Fintype W] [DecidableEq W] {S a p n : ℕ}

theorem palette_off_diagonal (r s f : ℝ) (e : W × W) (ne : e.1≠e.2) (x y : Spin W) (diff : x≠y) :
    edgeOp (palette r s f) e x y =
      if x = Function.update y e.1 (!(y e.1)) ∧ y e.2=false then -1 else 0 := by
  have update_iff : x = Function.update y e.1 (!(y e.1)) ↔
      (x e.1≠y e.1 ∧ x e.2=y e.2 ∧ ∀ i, i≠e.1 → i≠e.2 → x i=y i) := by
    constructor
    · rintro rfl; simp [Function.update_of_ne (Ne.symm ne)]
      intro i hi _; simp [Function.update_of_ne hi]
    · rintro ⟨hx,hy,h⟩; funext i
      by_cases h₁ : i=e.1
      · subst i; simp; cases a : x e.1 <;> cases b : y e.1 <;> simp_all
      · rw [Function.update_of_ne h₁]
        by_cases h₂ : i=e.2
        · simpa [h₂] using hy
        · exact h i h₁ h₂
  have test : (∀ i, i≠e.1 → i≠e.2 → x i=y i) → x e.1=y e.1 → x e.2=y e.2 → False := by
    intro h hu hv; apply diff; funext i
    by_cases h₁ : i=e.1
    · simpa [h₁] using hu
    by_cases h₂ : i=e.2
    · simpa [h₂] using hv
    exact h i h₁ h₂
  simp only [update_iff]
  unfold edgeOp palette
  split_ifs <;> simp_all <;> aesop

private theorem excited_different (i : Fin p) :
    excitedPin (S:=S) (a:=a) (n:=n) i ≠ desiredPins := by
  intro e
  have h := congrFun e (plusPin i)
  simp [excitedPin,plusPin,desiredPins] at h

theorem positive_pins_injective : Function.Injective (excitedPin (S:=S) (a:=a) (p:=p) (n:=n)) := by
  intro i j eq
  by_contra h
  have he := congrFun eq (plusPin i)
  simp [excitedPin,plusPin,desiredPins,h] at he

theorem positive_jump_gram (wp : Fin p → W) (i j : Fin p) :
    (positiveJump (S:=S) (a:=a) (n:=n) wp i)ᴴ * positiveJump wp j =
      if i=j then diagonal (fun y : Spin W => if y (wp i)=false then (1:ℂ) else 0) else 0 := by
  classical
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  by_cases eq : i=j
  · subst j
    by_cases xy : x=y <;> simp [positiveJump,ite_and,apply_ite,ite_mul,mul_ite,diagonal_apply,xy] <;> aesop
  · have distinct := fun h => eq (positive_pins_injective (S:=S) (a:=a) (n:=n) h)
    simp [positiveJump,ite_and,apply_ite,ite_mul,mul_ite,eq,distinct,Ne.symm distinct]

private theorem combine_eq {L R : Type*} {x y : Spin L} {s t : Spin R} :
    Sum.elim x s = Sum.elim y t ↔ x=y ∧ s=t := by
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun i => congrFun h (.inr i))⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem update_work {L R : Type*} [DecidableEq L] [DecidableEq R]
    (y : Spin L) (s : Spin R) (i : L) (v : Bool) :
    Function.update (Sum.elim y s) (.inl i) v = Sum.elim (Function.update y i v) s := by
  funext j; rcases j with j|j <;> simp [Function.update_apply] <;> split_ifs <;> simp_all

private theorem update_pin {L R : Type*} [DecidableEq L] [DecidableEq R]
    (y : Spin L) (s : Spin R) (i : R) (v : Bool) :
    Function.update (Sum.elim y s) (.inr i) v = Sum.elim y (Function.update s i v) := by
  funext j; rcases j with j|j <;> simp [Function.update_apply] <;> split_ifs <;> simp_all

theorem mix_leak_decomposition (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    mixLeak (S:=S) r s f wa wp wn = ∑ i, positiveJump wp i := by
  ext ⟨x,z⟩ y
  by_cases eq : z=desiredPins
  · subst z
    simp [mixLeak,Matrix.sum_apply,positiveJump,Ne.symm (excited_different _)]
  have distinct : Sum.elim x z ≠ Sum.elim y desiredPins := fun h => eq (combine_eq.mp h).2
  have term (e : MixEdges S a p n) :
      edgeOp (palette r s f) (mixPair wa wp wn e) (Sum.elim x z) (Sum.elim y desiredPins) =
      (match e with
       | .inr (.inr (.inl i)) => positiveJump wp i (x,z) y
       | _ => 0) := by
    have neq : (mixPair wa wp wn e).1 ≠ (mixPair wa wp wn e).2 := by
      rcases e with e|i|i|i <;> simp [mixPair,anchorPair]
    rw [palette_off_diagonal r s f _ neq _ _ distinct]
    rcases e with e | i | i | i
    · have hv : Sum.elim y desiredPins (mixPair wa wp wn (.inl e)).2 = true := rfl
      rw [hv]; simp
    · simp only [mixPair,Sum.elim_inl,Sum.elim_inr,update_work,combine_eq,eq,and_false,false_and,ite_false]
    · simp only [mixPair,Sum.elim_inl,Sum.elim_inr,update_pin,combine_eq,positiveJump,excitedPin,plusPin,and_assoc]
      have v : desiredPins (S:=S) (a:=a) (n:=n) (plusPin i) = false := rfl
      simp only [plusPin] at v
      simp only [v,Bool.not_false]
      split_ifs with h
      · exact (if_pos h).symm
      · exact (if_neg h).symm
    · simp only [mixPair,Sum.elim_inl,Sum.elim_inr,update_work,combine_eq,eq,and_false,false_and,ite_false]
  simp only [mixLeak,if_neg eq,graphOp,mixGraph,Finset.sum_image (mix_distinct_edges wa wp wn).injOn,
    Matrix.sum_apply]
  simp_rw [term]
  simp [Fintype.sum_sum_type,ActiveEdges,MixEdges]

theorem mix_leak_gram (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    (mixLeak (S:=S) r s f wa wp wn)ᴴ * mixLeak r s f wa wp wn =
      ∑ i, diagonal (fun y : Spin W => if y (wp i)=false then (1:ℂ) else 0) := by
  rw [mix_leak_decomposition,conjTranspose_sum,Matrix.sum_mul]
  simp_rw [Matrix.mul_sum,positive_jump_gram]
  simp

theorem mix_leak_budget (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    ((p:ℝ) • (1 : Matrix (Spin W) (Spin W) ℂ)-(mixLeak (S:=S) r s f wa wp wn)ᴴ * mixLeak r s f wa wp wn).PosSemidef := by
  rw [mix_leak_gram]
  let miss (y : Spin W) : ℂ := ∑ i, if y (wp i)=false then 0 else 1
  have eq : (p:ℝ) • (1 : Matrix (Spin W) (Spin W) ℂ) - ∑ i, diagonal (fun y : Spin W => if y (wp i)=false then (1:ℂ) else 0) = diagonal miss := by
    ext x y
    by_cases he : x=y
    · subst y
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,diagonal_apply_eq,one_apply_eq,
        Complex.real_smul,mul_one,miss]
      have total : (p:ℂ) = ∑ _ : Fin p, (1:ℂ) := by simp
      rw [Complex.ofReal_natCast,total,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    · simp [he,one_apply,diagonal_apply,Matrix.sum_apply]
  have positive : (diagonal miss).PosSemidef := PosSemidef.diagonal (fun y => Finset.sum_nonneg (fun i _ => by split_ifs <;> simp))
  exact eq.symm ▸ positive
end HYM072
