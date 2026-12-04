import Formal.ControlledCircuit
import Formal.Proof.ProgramResources
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem controlled_gate (g : Gate) (f k : ℕ) (dist : f≠k) (v : g.Valid) (hf : ¬g.Uses f) (hk : ¬g.Uses k)
    (s : State) (clean : s k=false) : run (g.control f k) s=(if s f then g.act s else s) ∧
    (∀ h∈g.control f k, h.Valid) ∧ (g.control f k).length≤3 := by
  have extb (b t : Bool) : ((b ^^ t) ^^ t)=b := by cases b <;> cases t <;> decide
  cases g with
  | flip t =>
    simp only [Gate.Uses] at hf hk
    refine ⟨?_,by simp [Gate.control,Gate.Valid,hf],by simp [Gate.control]⟩
    funext i
    by_cases eq : i=t <;> cases fl : s f <;> simp [Gate.control,run,Gate.act,Gate.trigger,Gate.target,eq,fl]
  | controlled a t =>
    simp only [Gate.Uses,not_or,Gate.Valid] at v hf hk
    refine ⟨?_,by simp [Gate.control,Gate.Valid,hf,v],by simp [Gate.control]⟩
    funext i
    by_cases eq : i=t <;> cases fl : s f <;> simp [Gate.control,run,Gate.act,Gate.trigger,Gate.target,eq,fl]
  | toffoli a b t =>
    simp only [Gate.Uses,not_or,Gate.Valid] at v hf hk
    refine ⟨?_,by simp [Gate.control,Gate.Valid,hf,hk,dist,v,Ne.symm hk.1,Ne.symm hk.2.1],by simp [Gate.control]⟩
    funext i
    by_cases eq : i=t <;> by_cases sk : i=k <;> cases fl : s f <;>
      simp_all [Gate.control,run,Gate.act,Gate.trigger,Gate.target,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2,
        Ne.symm v.1, Ne.symm v.2.1, Ne.symm dist]

theorem controlled_program (p : List Gate) (f k : ℕ) (dist : f≠k)
    (closed : ∀g∈p, g.Valid ∧ ¬g.Uses f ∧ ¬g.Uses k) (s : State) (clean : s k=false) :
    run (controlled f k p) s=(if s f then run p s else s) ∧
    (∀ g∈controlled f k p, g.Valid) ∧ (controlled f k p).length≤3*p.length := by
  induction p generalizing s with
  | nil => cases h : s f <;> simp [controlled,run,h]
  | cons g p ih =>
    obtain ⟨valid,flag,scratch⟩ := closed g (by simp)
    have tail := fun h (mem : h∈p) => closed h (List.mem_cons_of_mem g mem)
    have head := controlled_gate g f k dist valid flag scratch s clean
    have idle (j : ℕ) (unused : ¬g.Uses j) : g.act s j=s j := by
      have miss : j≠g.target := by cases g <;> simp_all [Gate.Uses,Gate.target]
      simp [Gate.act,miss]
    let st := run (g.control f k) s
    have ks : st k=false := by dsimp [st]; rw [head.1]; split <;> simp [idle k scratch,clean]
    have fs : st f=s f := by dsimp [st]; rw [head.1]; split <;> simp [idle f flag]
    obtain ⟨act,leg,count⟩ := ih tail st ks
    change run (g.control f k++controlled f k p) s=_ ∧ _ ∧ _
    refine ⟨?_,List.forall_mem_append.mpr ⟨head.2.1,leg⟩,?_⟩
    · rw [program_append]; change run (controlled f k p) st=_
      rw [act,fs]; dsimp [st]; rw [head.1]; cases s f <;> rfl
    · change (g.control f k++controlled f k p).length≤_
      rw [List.length_append,List.length_cons]; have := head.2.2; omega
end Circuit
end HYM072
