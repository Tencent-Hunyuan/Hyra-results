import Formal.FoldStack
import Mathlib.Tactic
namespace HYM072
namespace StackProgram

private theorem run_tail [DecidableEq K] (k : K) (pack : Option Bool → V) (guard : V → Bool)
    (flag : ∀ x, guard (pack x)=x.isSome) (p : Program K V) (all before after : List Bool)
    (ok : before++after=all) (data : List Bool → K → List Bool) (cost : ℕ) (v : V)
    (body : ∀ u b t, u++(b::t)=all → ∃ w, Within p ⟨pack (some b),Function.update (data u) k t⟩ cost
      ⟨w,Function.update (data (u++[b])) k t⟩) :
    Within (foldStack k pack guard p) ⟨v,Function.update (data before) k after⟩ (after.length*(cost+2)+2)
      ⟨pack none,Function.update (data all) k []⟩ := by
  let pop := Op.pop k (fun (_ : V) x => pack x)
  induction after generalizing before v with
  | nil =>
    simp only [List.append_nil] at ok; subst all
    have r := Executes.step pop ⟨v,Function.update (data before) k []⟩
    simp only [pop,Op.exec,Function.update_self,List.head?_nil,List.tail_nil,Function.update_idem] at r
    exact ⟨2,by simp,.seq r (.stop (flag none))⟩
  | cons b t ih =>
    obtain ⟨w,i,hi,one⟩ := body before b t ok
    obtain ⟨j,hj,run⟩ := ih (before++[b]) (by simpa [List.append_assoc] using ok) w
    cases run with
    | seq first rest =>
      cases first
      have r := Executes.step pop ⟨v,Function.update (data before) k (b::t)⟩
      simp only [pop,Op.exec,Function.update_self,List.head?_cons,List.tail_cons,Function.update_idem] at r
      have next := Executes.step pop ⟨w,Function.update (data (before++[b])) k t⟩
      have final := Executes.seq r (Executes.again (flag (some b)) (.seq one next) rest)
      refine ⟨_,?_,final⟩
      simp only [List.length_cons,Nat.succ_mul]; omega

theorem fold_stack_execution [DecidableEq K] (k : K) (pack : Option Bool → V) (guard : V → Bool)
    (flag : ∀ x, guard (pack x)=x.isSome) (p : Program K V) (x : List Bool)
    (data : List Bool → K → List Bool) (cost : ℕ) (v : V)
    (body : ∀ u b t, u++(b::t)=x → ∃ w, Within p ⟨pack (some b),Function.update (data u) k t⟩ cost
      ⟨w,Function.update (data (u++[b])) k t⟩) :
    Within (foldStack k pack guard p) ⟨v,Function.update (data []) k x⟩ (x.length*(cost+2)+2)
      ⟨pack none,Function.update (data x) k []⟩ := by
  exact run_tail k pack guard flag p x [] x rfl data cost v body

end StackProgram
end HYM072
