import Formal.PredicateCircuit
import Formal.Proof.ControlledCircuit
import Mathlib.Tactic
namespace HYM072
namespace Circuit

private theorem uses_target (g : Gate) : g.Uses g.target := by cases g <;> simp [Gate.target,Gate.Uses]
private theorem trigger_external (g h : Gate) (sep : ∀ j,g.Uses j → ¬h.Uses j) (s : State) :
    g.trigger (h.act s)=g.trigger s := by
  have val (j : ℕ) (hj : g.Uses j) : h.act s j=s j := by
    have ne : j≠h.target := fun eq => sep _ (eq ▸ hj) (uses_target h)
    simp [Gate.act,ne]
  cases g with
  | flip _ => rfl
  | controlled a t => exact val a (Or.inl rfl)
  | toffoli a b t => simp only [Gate.trigger,val a (Or.inl rfl),val b (Or.inr (Or.inl rfl))]

theorem disjoint_programs_commute (p q : List Gate)
    (sep : ∀ g∈p,∀ h∈q,∀ i,g.Uses i → ¬h.Uses i) (s : State) :
    run p (run q s)=run q (run p s) := by
  have single (g h : Gate) (s : State) (dis : ∀ j,g.Uses j → ¬h.Uses j) :
      g.act (h.act s)=h.act (g.act s) := by
    have rev := fun j (hh : h.Uses j) (hg : g.Uses j) => dis j hg hh
    have t : g.target≠h.target := fun e => dis _ (uses_target g) (e ▸ uses_target h)
    funext j
    by_cases a : j=g.target <;> by_cases b : j=h.target
    · exact (t (a.symm.trans b)).elim
    all_goals simp only [Gate.act,trigger_external g h dis,trigger_external h g rev]
              simp_all
  have many (g : Gate) (p : List Gate) (dis : ∀ h∈p,∀ i,g.Uses i → ¬h.Uses i) (s : State) :
      g.act (run p s)=run p (g.act s) := by
    induction p generalizing s with
    | nil => rfl
    | cons h p ih =>
      change g.act (run p (h.act s))=run p (h.act (g.act s))
      rw [ih (fun k hk => dis k (List.mem_cons_of_mem _ hk)),single g h s (dis h List.mem_cons_self)]
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    change run p (g.act (run q s))=run q (run p (g.act s))
    rw [many g q (sep g List.mem_cons_self)]
    exact ih (fun k hk => sep k (List.mem_cons_of_mem _ hk)) _

theorem predicate_activation (test body : List Gate) (f k : ℕ) (dist : f≠k)
    (valid : ∀ g∈test,g.Valid ∧ ¬g.Uses k)
    (closed : ∀ g∈body,g.Valid ∧ ¬g.Uses f ∧ ¬g.Uses k)
    (disjoint : ∀ g∈test,∀ h∈body,∀ i,g.Uses i → ¬h.Uses i)
    (s : State) (clean : s k=false) :
    let q := predicateProgram test body f k
    run q s=(if run test s f then run body s else s) ∧
    q.length≤2*test.length+3*body.length ∧ ∀ g∈q,g.Valid := by
  let x := run test s
  have z : x k=false := (program_untouched test k s (fun g hg eq => (valid g hg).2 (eq ▸ uses_target g))).trans clean
  have spec := controlled_program body f k dist closed x z
  have v := fun g hg => (valid g hg).1
  have undo := program_reverse test v s
  have swap := disjoint_programs_commute test.reverse body (fun g hg => disjoint g (List.mem_reverse.mp hg)) x
  refine ⟨?_,?_,?_⟩
  · simp only [predicateProgram,program_append]
    change run test.reverse (run (controlled f k body) x)=_
    rw [spec.1]; cases flag : x f <;> simp only [flag,Bool.false_eq_true,ite_false,ite_true,Bool.true_eq,if_false,if_true]
    · simpa [x,flag] using undo
    · rw [swap]; change run body (run test.reverse (run test s))=_
      rw [undo]; simp_all [x]
  · simp only [predicateProgram,List.length_append,List.length_reverse]; have := spec.2.2; omega
  · exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨v,spec.2.1⟩,fun _ hg => v _ (List.mem_reverse.mp hg)⟩
end Circuit
end HYM072
