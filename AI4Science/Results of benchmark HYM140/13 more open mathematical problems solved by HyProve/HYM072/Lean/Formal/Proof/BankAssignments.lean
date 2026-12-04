import Formal.BankAssignments
import Formal.Proof.AssemblyScales
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan Polynomial

variable {I J D : Type}

theorem reindexed_word (f : I → J) (e : WordExpr I) (x : J → ℕ) :
    (reindexWord f e).eval x=e.eval (fun i => x (f i)) := by
  induction e with
  | constant | input => rfl
  | bin op p q hp hq => simp only [reindexWord,WordExpr.eval,hp,hq]

theorem unassigned_bank (source : I → Public) (dest : D → Public) (terms : D → WordExpr I) (b : Bank)
    (ds : List D) (j : Public) (h : ∀ d∈ds,j≠dest d) : bankBatch source dest terms b ds j=b j := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [bankBatch,Function.update_of_ne (h d List.mem_cons_self)]
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem assigned_bank (source : I → Public) (dest : D → Public) (inj : Function.Injective dest)
    (terms : D → WordExpr I) (b : Bank) (ds : List D) (d : D) (h : d∈ds) :
    bankBatch source dest terms b ds (dest d)=wordNat ((terms d).eval (fun i => value (b (source i)))) := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    by_cases eq : d=a
    · subst a; exact Function.update_self ..
    · rw [bankBatch,Function.update_of_ne (fun e => eq (inj e))]
      exact ih (List.mem_cons.mp h |>.resolve_left eq)

theorem word_batch_program (source : I → Public) (dest : D → Public) (terms : D → WordExpr I)
    (disjoint : ∀ i d,source i≠dest d) (ds : List D) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    (∀ i,(start b i).length≤B) → Runs a (start b) (start (bankBatch source dest terms b ds)) (P.eval B) := by
  induction ds with
  | nil =>
    obtain ⟨a,P,run⟩ := straight_program ([] : List (Instruction R))
    exact ⟨a,P,fun b B sz => run _ _ B sz rfl⟩
  | cons d ds ih =>
    obtain ⟨a,P,run⟩ := ih
    let e := reindexWord (fun i => (Reg.slot (source i):R)) (terms d)
    obtain ⟨c,Q,step⟩ := bank_natural_writer e (dest d)
    refine ⟨a.seq c,P+Q.comp (Polynomial.X+P),?_⟩; intro b B width
    let mid := bankBatch source dest terms b ds
    have front := run b B width
    have last := step mid _ (WeightedRecords.stack_width_after front width)
    have clean : (fun i => vbank mid (.slot (source i)))=(fun i => value (b (source i))) := by
      funext i; exact congrArg value (unassigned_bank source dest terms b ds (source i) (fun d _ => disjoint i d))
    have val : e.eval (vbank mid)=(terms d).eval (fun i => value (b (source i))) := (reindexed_word _ _ _).trans (congrArg _ clean)
    rw [val] at last
    simpa only [bankBatch,mid,eval_add,eval_comp,eval_X] using run_sequence _ _ _ _ _ _ _ front last
end HYM072.AssemblyInput
