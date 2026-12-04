import Formal.VerifierCode
import Formal.Proof.BankCertificate
import Formal.Proof.GraphDecision
import Formal.Proof.GraphSize
import Mathlib.Tactic
namespace HYM072
open Circuit Encoding Matrix

private theorem peak_scalar_empty (c : ℝ) :
    matrixPeak (c • (1 : Matrix (Spin (Fin 0)) (Spin (Fin 0)) ℂ))=c := by
  let A : Matrix (Spin (Fin 0)) (Spin (Fin 0)) ℂ := 0
  have z : matrixGround A=0 := by
    have : Nonempty {x : EuclideanSpace ℂ (Spin (Fin 0)) // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
    simp [A,matrixGround,ground]
  have h := matrixGround_sub_scalar A (by simp [A]) c
  rw [z] at h
  simpa [matrixPeak,A] using congrArg Neg.neg h

private def emptyWitness : Spin (Fin 0) := fun _ => false

private theorem constant_entry {W C : Type} [Fintype C] [DecidableEq C] [DecidableEq W]
    (p : Bool × (W×C) → Bool × (W×C)) (x : W)
    (eq : ∀ c d : C, (p (false,x,c)).2=(p (false,x,d)).2) :
    acceptanceEntry p x x= ((Fintype.card C:ℚ)*(Fintype.card C))/(2*Fintype.card C) := by
  unfold acceptanceEntry
  congr 1
  calc
    _ = ∑ _c : C, ∑ _d : C, (1:ℚ) := by
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      exact if_pos (eq c d)
    _ = _ := by simp

theorem constant_circuit_probabilities : halfCode.peak=1/2 ∧ acceptCode.peak=1 := by
  have sameH (c d : Fin 1 × Fin 1) : (halfCode.action (false,emptyWitness,c)).2 =
      (halfCode.action (false,emptyWitness,d)).2 := by rw [Subsingleton.elim c d]
  have sameA (c d : Fin 1 × Fin 2) : (acceptCode.action (false,emptyWitness,c)).2 =
      (acceptCode.action (false,emptyWitness,d)).2 := by
    apply Prod.ext (by funext i; exact Fin.elim0 i)
    apply Prod.ext (Subsingleton.elim (α:=Fin 1) _ _)
    obtain ⟨s,c⟩ := c; obtain ⟨t,d⟩ := d
    fin_cases s; fin_cases t; fin_cases c <;> fin_cases d <;> rfl
  have entryHalf : acceptanceEntry halfCode.action emptyWitness emptyWitness=1/2 := by
    apply (constant_entry halfCode.action emptyWitness (fun c d => sameH c d)).trans
    norm_num [halfCode]
  have entryOne : acceptanceEntry acceptCode.action emptyWitness emptyWitness=1 := by
    apply (constant_entry acceptCode.action emptyWitness (fun c d => sameA c d)).trans
    norm_num [acceptCode]
  have matHalf : programAcceptance halfCode.action=(1/2:ℝ) • (1 : Matrix (Spin (Fin 0)) (Spin (Fin 0)) ℂ) := by
    ext (x : Spin (Fin 0)) (y : Spin (Fin 0))
    have hx : x=emptyWitness := by funext i; exact Fin.elim0 i
    have hy : y=emptyWitness := by funext i; exact Fin.elim0 i
    subst x; subst y
    simp [programAcceptance,entryHalf,Matrix.smul_apply,Matrix.one_apply,Complex.real_smul]
  have matOne : programAcceptance acceptCode.action=(1:ℝ) • (1 : Matrix (Spin (Fin 0)) (Spin (Fin 0)) ℂ) := by
    ext (x : Spin (Fin 0)) (y : Spin (Fin 0))
    have hx : x=emptyWitness := by funext i; exact Fin.elim0 i
    have hy : y=emptyWitness := by funext i; exact Fin.elim0 i
    subst x; subst y
    simp [programAcceptance,entryOne,Matrix.one_apply]
  exact ⟨(congrArg matrixPeak matHalf).trans (peak_scalar_empty _),
    (congrArg matrixPeak matOne).trans (peak_scalar_empty _)⟩

theorem wire_edge_count (z : GraphWire) : (graphOn z.1 z.2.1).edges.card≤z.2.1.length := by
  apply le_trans _ z.2.1.toFinset_card_le
  apply Finset.card_le_card_of_injOn (fun e : Fin z.1 × Fin z.1 => (e.1.val,e.2.val))
  · intro e he; exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2.2
  · intro e he f hf eq
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
end HYM072
