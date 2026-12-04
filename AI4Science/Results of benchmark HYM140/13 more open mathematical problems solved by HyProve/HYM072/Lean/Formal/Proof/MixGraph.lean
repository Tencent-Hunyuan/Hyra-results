import Formal.MixGraph
import Formal.Proof.Anchors
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {S a p n : ℕ}

theorem mix_distinct_edges (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    Function.Injective (mixPair (S:=S) wa wp wn) := by
  intro e t he
  rcases e with e | i | i | i <;> rcases t with t | j | j | j <;> simp_all [mixPair,anchorPair]
  exact pin_edges_distinct (Prod.ext he.1 he.2)

theorem mix_graph_counts (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    (mixGraph S wa wp wn).edges.card = S^2+S*(a+p+n)+(a+p+n) ∧
    Fintype.card (MixVertex W S a p n) = Fintype.card W+2*S+(a+p+n) := by
  have h := pin_counts (S:=S) (mA:=a) (mP:=p) (mN:=n)
  simp [mixGraph,Finset.card_image_of_injective _ (mix_distinct_edges ..),
    MixEdges,ActiveEdges,MixVertex,PinVertex,h.2]
  omega

set_option maxHeartbeats 1200000 in
theorem mix_low_matrix (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) (r s f : ℝ) :
    (graphOp (palette r s f) (mixGraph S wa wp wn)).submatrix
        (fun x => Sum.elim x desiredPins) (fun x => Sum.elim x desiredPins) =
      (((S^2+S*(a+p+n):ℕ):ℝ)*(s+f)) • 1 + activeNominal wa wp wn r s f := by
  let lab := fun x : Spin W => Sum.elim x (desiredPins (S:=S) (a:=a) (p:=p) (n:=n))
  have core (e : PinEdges S a p n) (x y : Spin W) :
      edgeOp (palette r s f) (mixPair wa wp wn (.inl e)) (lab x) (lab y) =
        if x=y then ((s+f:ℝ):ℂ) else 0 := by
    have test : (∀ i, i≠(mixPair wa wp wn (.inl e)).1 → i≠(mixPair wa wp wn (.inl e)).2 →
      lab x i=lab y i) ↔ x=y := by
      constructor
      · intro hin; funext w; exact hin (.inl w) (by simp [mixPair]) (by simp [mixPair])
      · rintro rfl _ _ _; rfl
    simp [edgeOp,test,mixPair,anchorPair,lab,desiredPins,palette,spinSign,funext_iff]
  have active (e : ActiveEdges a p n) (x y : Spin W) :
      edgeOp (palette r s f) (mixPair wa wp wn (.inr e)) (lab x) (lab y) =
      (match e with
       | .inl i => monoSite (nominalOne r s f 0) (wa i)
       | .inr (.inl i) => monoSite (nominalOne r s f 1) (wp i)
       | .inr (.inr i) => monoSite (nominalOne r s f 2) (wn i)) x y := by
    rcases e with i | i | i
    all_goals simp only [edgeOp,mixPair,lab,monoSite,Sum.forall,Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,not_false_eq_true,true_implies,implies_true,and_true,
      desiredPins]
    all_goals split_ifs <;> try rfl
    all_goals simp [nominalOne,palette,spinSign] <;> split_ifs <;> simp_all
  ext x y
  simp only [graphOp,mixGraph,submatrix_apply,Finset.sum_image (mix_distinct_edges wa wp wn).injOn,
    Matrix.sum_apply,activeNominal,Matrix.smul_apply,Matrix.add_apply,one_apply]
  rw [Fintype.sum_sum_type]
  change (∑ e : PinEdges S a p n, edgeOp _ (mixPair wa wp wn (.inl e)) (lab x) (lab y)) + (∑ e : ActiveEdges a p n, edgeOp _ (mixPair wa wp wn (.inr e)) (lab x) (lab y)) = _
  simp_rw [core,active]
  simp [Fintype.sum_sum_type, (pin_counts (S:=S) (mA:=a) (mP:=p) (mN:=n)).2,Complex.real_smul]
  split_ifs <;> simp_all <;> push_cast <;> ring
end HYM072
