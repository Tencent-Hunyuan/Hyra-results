import Formal.Drain
import Mathlib.Tactic

namespace HYM072
namespace StackProgram

private theorem run_from [DecidableEq K] (k : K) (p : Program K Flag) (x : List Bool) (i : ℕ)
    (data : ℕ → K → List Bool) (cost : ℕ) (v : Flag)
    (body : ∀ j, i ≤ j → j < i+x.length → ∀ (b : Bool) (rest : List Bool), ∃ w,
      Within p ⟨some b,Function.update (data j) k rest⟩ cost
        ⟨w,Function.update (data (j+1)) k rest⟩) :
    Within (consume k p) ⟨v,Function.update (data i) k x⟩ (x.length*(cost+2)+2)
      ⟨none,Function.update (data (i+x.length)) k []⟩ := by
  induction x generalizing i v with
  | nil =>
    have read := Executes.step (takeFlag k) (⟨v,Function.update (data i) k []⟩ : Memory _ _)
    simp only [takeFlag,Op.exec,Function.update_self,List.head?_nil,List.tail_nil,Function.update_idem] at read
    exact ⟨2,by simp,.seq read (.stop rfl)⟩
  | cons b x ih =>
    obtain ⟨w,m,hm,work⟩ := body i le_rfl (by simp) b x
    obtain ⟨n,hn,rest⟩ := ih (i+1) w (fun j lo hi => body j (by omega) (by simp; omega))
    cases rest with
    | seq first last =>
      cases first
      have read := Executes.step (takeFlag k) (⟨v,Function.update (data i) k (b::x)⟩ : Memory _ _)
      simp only [takeFlag,Op.exec,Function.update_self,List.head?_cons,List.tail_cons,Function.update_idem] at read
      have next := Executes.step (takeFlag k) (⟨w,Function.update (data (i+1)) k x⟩ : Memory _ _)
      have run := Executes.seq read (Executes.again (c:=Option.isSome) rfl (Executes.seq work next) last)
      rw [show i+1+x.length=i+(b::x).length by simp; omega] at run
      refine ⟨_,?_,run⟩
      simp only [List.length_cons,Nat.succ_mul]; omega

theorem consume_stack_execution [DecidableEq K] (k : K) (p : Program K Flag) (x : List Bool)
    (data : ℕ → K → List Bool) (cost : ℕ) (v : Flag)
    (body : ∀ j, j < x.length → ∀ (b : Bool) (rest : List Bool), ∃ w,
      Within p ⟨some b,Function.update (data j) k rest⟩ cost
        ⟨w,Function.update (data (j+1)) k rest⟩) :
    Within (consume k p) ⟨v,Function.update (data 0) k x⟩ (x.length*(cost+2)+2)
      ⟨none,Function.update (data x.length) k []⟩ := by
  simpa using run_from k p x 0 data cost v (fun j _ hj => body j (by simpa using hj))

end StackProgram
end HYM072
