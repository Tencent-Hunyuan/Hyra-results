import Formal.MixHigh
import Formal.Proof.MixGraph
import Formal.Proof.PinPenalty
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem edge_identity (e : V × V) : edgeOp (1 : Interaction) e = 1 := by
  ext x y
  by_cases he : x=y
  · subst y; simp [edgeOp,one_apply]
  · have hn : (x e.1,x e.2)=(y e.1,y e.2) → (∀ i, i≠e.1 → i≠e.2 → x i=y i) → False := by
      intro h hs; apply he; funext i
      by_cases eq : i=e.1
      · subst i; exact congrArg Prod.fst h
      by_cases eq' : i=e.2
      · subst i; exact congrArg Prod.snd h
      exact hs i eq eq'
    simp [edgeOp,one_apply,he]
    intro h h₁ h₂; exact hn (Prod.ext h₁ h₂) h

theorem edge_scalar_shift (h : Interaction) (e : V × V) (c : ℝ) :
    edgeOp (h-c • 1) e = edgeOp h e - c • 1 := by
  conv_rhs => rw [← edge_identity e]
  ext x y
  simp only [edgeOp,Matrix.sub_apply,Matrix.smul_apply]
  split_ifs <;> simp

theorem pin_edge_on_product (h : Interaction) (e : V × V) :
    (edgeOp h ((Sum.inr e.1,Sum.inr e.2) : (W ⊕ V) × (W ⊕ V))).submatrix
      (fun z : Spin W × Spin V => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2) =
      (1 : Matrix (Spin W) (Spin W) ℂ) ⊗ₖ edgeOp h e := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [submatrix_apply,edgeOp,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    reduceCtorEq,not_false_eq_true,true_implies,Sum.inr.injEq,kronecker_apply,one_apply]
  by_cases eq : x=y
  · subst y; simp
  · have ne : ¬ ∀ k, x k=y k := fun h => eq (funext h)
    simp [eq,ne]

theorem palette_energy_floor (r s f : ℝ) (hf : f<0) (sep : 5/4<r-s-f) :
    (palette r s f-(s+f) • 1).PosSemidef := by
  have pp : ((1 : Interaction)-pinProjector).PosSemidef := by
    have eq : (1 : Interaction)-pinProjector = diagonal (fun i => if i=(false,true) then (0:ℂ) else 1) := by
      ext x y; by_cases e : x=y <;> simp [pinProjector,one_apply,diagonal_apply,e] <;> split_ifs <;> simp_all
    rw [eq]; apply PosSemidef.diagonal; intro i
    change 0 ≤ if _ then (0:ℂ) else 1
    split_ifs <;> simp
  simpa using (pin_psd r s f).add (pp.smul (pin_gap_positive r s f hf sep).le)

theorem mixed_graph_floor {S a p n : ℕ} (r s f : ℝ) (hf : f<0) (sep : 5/4<r-s-f)
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    (mixOnProduct (S:=S) r s f wa wp wn -
      (((S^2+S*(a+p+n)+(a+p+n):ℕ):ℝ)*(s+f)) • 1 -
      (pinGap r s f*S) • ((1 : Matrix (Spin W) (Spin W) ℂ) ⊗ₖ outsidePin S a p n)).PosSemidef := by
  let lab := fun z : Spin W × Spin (PinVertex S a p n) => Sum.elim z.1 z.2
  let shifted := palette r s f - (s+f) • 1
  have anchor := (PosSemidef.one (n:=Spin W) (R:=ℂ)).kronecker (anchor_penalty_gap r s f hf sep S a p n)
  have active := posSemidef_sum Finset.univ (fun (e : ActiveEdges a p n) _ =>
    (edge_positive shifted (palette_energy_floor r s f hf sep) (mixPair (S:=S) wa wp wn (.inr e))).submatrix lab)
  have split : mixOnProduct (S:=S) r s f wa wp wn - (((S^2+S*(a+p+n)+(a+p+n):ℕ):ℝ)*(s+f)) • 1 =
      ∑ e : MixEdges S a p n, (edgeOp shifted (mixPair wa wp wn e)).submatrix lab lab := by
    have count : Fintype.card (MixEdges S a p n) = S^2+S*(a+p+n)+(a+p+n) := by
      simp [MixEdges,ActiveEdges,(pin_counts (S:=S) (mA:=a) (mP:=p) (mN:=n)).2,add_assoc]
    have inj : Function.Injective lab := (Equiv.sumArrowEquivProdArrow W (PinVertex S a p n) Bool).symm.injective
    have one : (1 : Matrix (Spin (MixVertex W S a p n)) (Spin (MixVertex W S a p n)) ℂ).submatrix lab lab = 1 := by
      ext x y; simp [one_apply,inj.eq_iff]
    simp only [shifted,edge_scalar_shift,Matrix.submatrix_sub,Matrix.submatrix_smul,one,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,count,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 1
    ext x y
    simp [mixOnProduct,graphOp,mixGraph,lab,Finset.sum_image (mix_distinct_edges wa wp wn).injOn,Matrix.sum_apply]
    have hxy : Sum.elim x.1 x.2 = Sum.elim y.1 y.2 ↔ x=y := inj.eq_iff
    simp only [one_apply,hxy]
    ring
  rw [split,Fintype.sum_sum_type]
  have core (e : PinEdges S a p n) :
      (edgeOp shifted (mixPair wa wp wn (.inl e))).submatrix lab lab =
        (1 : Matrix (Spin W) (Spin W) ℂ) ⊗ₖ edgeOp shifted (anchorPair e) := pin_edge_on_product _ _
  simp_rw [core]
  convert anchor.add active using 1
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,
    kronecker_apply,anchorPenalty,Complex.real_smul,shifted,Finset.mul_sum,mul_sub]
  ring
end HYM072
