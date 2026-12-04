import Formal.PinPenalty
import Formal.Proof.Anchors
import Formal.Proof.Pin
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edge_positive (h : Interaction) (hp : h.PosSemidef) (e : V × V) :
    (edgeOp h e).PosSemidef := by
  let R := {i : V // i ≠ e.1 ∧ i ≠ e.2}
  let idx := fun x : Spin V => ((x e.1,x e.2),fun i : R => x i)
  have idn : edgeOp h e = (h ⊗ₖ (1 : Matrix (Spin R) (Spin R) ℂ)).submatrix idx idx := by
    ext x y
    have test : (∀ i, i ≠ e.1 → i ≠ e.2 → x i=y i) ↔
        (fun i : R => x i) = (fun i : R => y i) := by
      constructor
      · intro hs; funext i; exact hs _ i.2.1 i.2.2
      · intro hs i h₁ h₂; exact congrFun hs ⟨i,h₁,h₂⟩
    simp [edgeOp,idx,one_apply,test,Matrix.kronecker_apply, mul_ite]
  rw [idn]
  exact (hp.kronecker PosSemidef.one).submatrix idx

private theorem edge_sub_smul (h k : Interaction) (c : ℝ) (e : V × V) :
    edgeOp (h - c • k) e = edgeOp h e - c • edgeOp k e := by
  ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, edgeOp]; split_ifs <;> simp

private theorem bad_projector (e : V × V) :
    edgeOp (1-pinProjector) e = diagonal fun x =>
      if (x e.1,x e.2) = (false,true) then 0 else 1 := by
  ext x y
  by_cases eq : x=y
  · subst y; simp [edgeOp,pinProjector,diagonal_apply,one_apply]; split_ifs <;> norm_num
  · have ht : ¬ ((x e.1,x e.2)=(y e.1,y e.2) ∧ ∀ i, i ≠ e.1 → i ≠ e.2 → x i=y i) := by
      rintro ⟨he,hs⟩
      apply eq; funext i
      by_cases ha : i=e.1
      · subst i; exact congrArg Prod.fst he
      by_cases hb : i=e.2
      · subst i; exact congrArg Prod.snd he
      exact hs i ha hb
    simp [edgeOp,pinProjector,diagonal_apply,one_apply,eq]
    split_ifs <;> simp_all

theorem anchor_penalty_gap (r s f : ℝ) (hf : f < 0) (hsep : 5/4 < r-s-f)
    (S a p n : ℕ) :
    (anchorPenalty r s f S a p n - (pinGap r s f * S) • outsidePin S a p n).PosSemidef := by
  classical
  let γ := pinGap r s f
  have hγ : 0 ≤ γ := (pin_gap_positive r s f hf hsep).le
  let bad (e : PinEdges S a p n) (x : Spin (PinVertex S a p n)) : ℂ :=
    if (x (anchorPair e).1,x (anchorPair e).2)=(false,true) then 0 else 1
  have hlocal (e : PinEdges S a p n) :
      (edgeOp (palette r s f - (s+f) • 1) (anchorPair e) - γ • diagonal (bad e)).PosSemidef := by
    rw [show diagonal (bad e) = edgeOp (1-pinProjector) (anchorPair e) from (bad_projector _).symm,
      ← edge_sub_smul]
    exact edge_positive _ (pin_psd r s f) _
  have hsum := posSemidef_sum Finset.univ (fun e _ => hlocal e)
  have hcount (x : Spin (PinVertex S a p n)) :
      (∑ e, bad e x) = ((violatedPins (x ∘ Sum.inl) (x ∘ Sum.inr)).card : ℂ) := by
    unfold violatedPins
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    cases hz : x (.inl (pinEndpoints e).1) <;> cases ho : x (.inr (pinEndpoints e).2) <;>
      simp [bad,anchorPair,hz,ho]
  let extra (x : Spin (PinVertex S a p n)) : ℝ :=
    γ * ((violatedPins (x ∘ Sum.inl) (x ∘ Sum.inr)).card - if goodAnchor x then 0 else (S:ℝ))
  have hx (x) : 0 ≤ extra x := by
    unfold extra; apply mul_nonneg hγ
    split_ifs with hg
    · simp
    · have wrong : (∃ i, (x ∘ Sum.inl) i = true) ∨ ∃ i, (x ∘ Sum.inr) i = false := by
        by_contra! clean
        apply hg
        exact ⟨fun i => by simpa [Function.comp_apply] using clean.1 i,
          fun i => by simpa [Function.comp_apply] using clean.2 i⟩
      exact sub_nonneg.mpr (by exact_mod_cast wrong_anchor_violations _ _ wrong)
  have hd := PosSemidef.diagonal (fun x => show 0 ≤ (extra x : ℂ) by exact_mod_cast hx x)
  convert hsum.add hd using 1
  ext x y
  by_cases eq : x=y
  · subst y
    simp only [anchorPenalty, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      diagonal_apply_eq, outsidePin, Finset.sum_sub_distrib, ← Finset.smul_sum, hcount]
    unfold extra
    split_ifs <;> simp [γ,Complex.real_smul] <;> push_cast <;> ring
  · simp [anchorPenalty,Matrix.sum_apply, outsidePin,eq, diagonal_apply_ne _ eq]
end HYM072
