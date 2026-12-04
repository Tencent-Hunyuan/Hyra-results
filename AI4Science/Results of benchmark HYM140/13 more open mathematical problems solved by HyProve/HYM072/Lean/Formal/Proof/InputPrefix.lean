import Formal.InputPrefix
import Formal.Proof.SequenceMachine
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace InputPrefix
open Turing
open MachineCleanup (Run)
open SequenceMachine (seq_run transport init_rd halt_rd init_up halt_up)

private theorem base_up (a : FinTM2) (s : ∀ k,List (a.Γ k)) (t buf) (k : a.K) (x : List (a.Γ k)) :
    Function.update (memory a s t buf) (.inl k) x=memory a (Function.update s k x) t buf := by
  funext j; rcases j with j|b
  · by_cases e : j=k
    · subst j; simp [memory]
    · simp [memory,e,Function.update]
  · cases b <;> rfl

private theorem tmp_up (a : FinTM2) (s : ∀ k,List (a.Γ k)) (t buf x) :
    Function.update (memory a s t buf) (.inr false) x=memory a s x buf := by
  funext j; rcases j with k|b; rfl; cases b <;> rfl

private theorem saved_up (a : FinTM2) (s : ∀ k,List (a.Γ k)) (t buf x) :
    Function.update (memory a s t buf) (.inr true) x=memory a s t x := by
  funext j; rcases j with k|b; rfl; cases b <;> rfl

private theorem eval (a : FinTM2) (saved : List (a.Γ a.k₀)) (p : a.Stmt) (v : a.σ) (s : ∀ k,List (a.Γ k)) :
    TM2.stepAux (lift a p) (v,none) (memory a s [] saved)=embedded a saved (TM2.stepAux p v s) := by
  induction p generalizing v s with
  | push k f p ih | pop k f p ih => simp only [lift,TM2.stepAux,base_up,Function.comp_apply]; exact ih _ _
  | peek k f p ih | load f p ih => exact ih _ _
  | branch f p q hp hq => cases h : f v <;> simp [lift,TM2.stepAux,h,hp,hq]
  | goto | halt => rfl

private theorem prepare (a : FinTM2) (convert : a.Γ a.k₀ → a.Γ a.k₁) (blank : a.Γ a.k₀) (w : List (a.Γ a.k₀)) :
    Run (machine a convert blank) (initList (machine a convert blank) w) (2*w.length+2)
      (embedded a w.reverse (initList a w)) := by
  let t := machine a convert blank
  have copy (x buf : List (a.Γ a.k₀)) : Run t (preparing a .copy x buf buf) (x.length+1)
      (preparing a .restore [] (x.reverse++buf) (x.reverse++buf)) := by
    induction x generalizing buf with
    | nil =>
      change some (TM2.stepAux (phase a convert blank .copy) _ _)=_
      simp [phase,TM2.stepAux,preparing,init_rd,base_up,init_up,memory]
    | cons b x ih =>
      have one : Run t (preparing a .copy (b::x) buf buf) 1 (preparing a .copy x (b::buf) (b::buf)) := by
        change some (TM2.stepAux (phase a convert blank .copy) _ _)=_
        simp only [phase,preparing,TM2.stepAux,memory,init_rd,List.head?_cons,List.tail_cons,base_up,init_up,tmp_up,saved_up]
        rfl
      simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq_run t one (ih (b::buf))
  have restore (buf x saved : List (a.Γ a.k₀)) : Run t (preparing a .restore x buf saved) (buf.length+1)
      (embedded a saved (initList a (buf.reverse++x))) := by
    induction buf generalizing x with
    | nil =>
      change some (TM2.stepAux (phase a convert blank .restore) _ _)=_
      simp [phase,TM2.stepAux,preparing,embedded,tmp_up,memory,initList]
    | cons b buf ih =>
      have one : Run t (preparing a .restore x (b::buf) saved) 1 (preparing a .restore (b::x) buf saved) := by
        change some (TM2.stepAux (phase a convert blank .restore) _ _)=_
        simp only [phase,preparing,TM2.stepAux,memory,init_rd,List.head?_cons,List.tail_cons,base_up,init_up,tmp_up]
        rfl
      simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq_run t one (ih (b::x))
  have start : initList t w=preparing a .copy w [] [] := by
    unfold initList preparing; congr 1; funext j; rcases j with k|b
    · by_cases e : k=a.k₀
      · subst k; simp [t,machine,memory,initList]
      · simp [t,machine,memory,initList,e]
    · cases b <;> simp [t,machine,memory]
  rw [start,show 2*w.length+2=(w.length+1)+(w.reverse.length+1) by simp; omega]
  exact seq_run t (by simpa using copy w []) (by simpa using restore w.reverse [] w.reverse)

private theorem finish (a : FinTM2) (convert : a.Γ a.k₀ → a.Γ a.k₁) (blank : a.Γ a.k₀)
    (saved : List (a.Γ a.k₀)) (out : List (a.Γ a.k₁)) :
    Run (machine a convert blank) (embedded a saved (haltList a out)) (saved.length+1)
      (haltList (machine a convert blank) (saved.reverse.map convert++out)) := by
  let t := machine a convert blank
  induction saved generalizing out with
  | nil =>
    change some (TM2.stepAux (phase a convert blank .finish) _ _)=_
    simp only [phase,embedded,TM2.stepAux,memory,haltList,List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,saved_up]
    congr 2
    funext j; rcases j with k|b
    · by_cases e : k=a.k₁
      · subst k; simp [machine,memory]
      · simp [machine,memory,e]
    · cases b <;> simp [machine,memory]
  | cons b saved ih =>
    have one : Run t (embedded a (b::saved) (haltList a out)) 1 (embedded a saved (haltList a (convert b::out))) := by
      change some (TM2.stepAux (phase a convert blank .finish) _ _)=_
      simp only [phase,TM2.stepAux,memory,embedded,halt_rd,List.head?_cons,List.tail_cons,saved_up,base_up,halt_up]
      rfl
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seq_run t one (ih (convert b::out))

theorem prepend_mapped_input (f : Bits → Bits) (M : TM2ComputableInPolyTime id id f) (mapBit : Bool → Bool) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => w.map mapBit++f w)) := by
  let a := M.tm
  let cv := fun x => M.outputAlphabet.symm (mapBit (M.inputAlphabet x))
  let blank := M.inputAlphabet.symm false
  let t := machine a cv blank
  refine ⟨{tm:=t,inputAlphabet:=M.inputAlphabet,outputAlphabet:=M.outputAlphabet,
           time:=M.time+3*Polynomial.X+3,outputsFun:=?_}⟩
  intro raw; apply Classical.choice
  let w := raw.map M.inputAlphabet.symm
  let o := (f raw).map M.outputAlphabet.symm
  let r := M.outputsFun raw
  have mid := transport a t (embedded a w.reverse) (by
    rintro ⟨l,v,s⟩ q h
    cases l with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (a.m l) v s)=some q at h
      cases Option.some.inj h
      change some (TM2.stepAux (lift a (a.m l)) _ _)=_
      rw [eval]) r.steps _ _ r.evals_in_steps
  have whole := seq_run t (seq_run t (prepare a cv blank w) mid) (finish a cv blank w.reverse o)
  have answer : w.reverse.reverse.map cv++o=(raw.map mapBit++f raw).map M.outputAlphabet.symm := by
    simp [w,o,cv,List.map_map,Function.comp_def]
  rw [answer] at whole
  have le : r.steps≤M.time.eval raw.length := r.steps_le_m
  exact ⟨⟨⟨_,whole⟩,by simp [w,Polynomial.eval_add,Polynomial.eval_mul]; omega⟩⟩

end InputPrefix
end HYM072
