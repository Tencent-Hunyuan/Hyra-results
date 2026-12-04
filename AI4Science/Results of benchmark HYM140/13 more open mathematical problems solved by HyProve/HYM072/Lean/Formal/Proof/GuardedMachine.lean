import Formal.GuardedMachine
import Formal.Proof.MachineCleanup
import Formal.Proof.AssemblySize
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace GuardedMachine
open Turing Polynomial

private theorem eval (tm : FinTM2) (p : tm.Stmt) (v : tm.σ) (s : ∀ k,List (tm.Γ k)) :
    let c := TM2.stepAux p v s
    TM2.stepAux (lift tm p) (v,true) s=⟨c.l.map some,(c.var,true),c.stk⟩ := by
  induction p generalizing v s with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih _ _
  | branch b p q hp hq => cases h : b v <;> simp [lift,TM2.stepAux,h,hp,hq]
  | goto | halt => rfl

private theorem tick (tm : FinTM2) (test : tm.Γ tm.k₀ → Bool) (c : tm.Cfg) :
    clockTick (machine tm test) (embedded tm test c)=embedded tm test (clockTick tm c) := by
  rcases c with ⟨l,v,s⟩; cases l with
  | none => rfl
  | some q => exact eval tm (tm.m q) v s

private theorem steps (tm : FinTM2) (test : tm.Γ tm.k₀ → Bool) (c : tm.Cfg) (n : ℕ) :
    (clockTick (machine tm test))^[n] (embedded tm test c)=embedded tm test ((clockTick tm)^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,tick]

private theorem first (tm : FinTM2) (test : tm.Γ tm.k₀ → Bool) (w : List (tm.Γ tm.k₀)) :
    let t := machine tm test
    clockTick t (initList t w)=(if (w.head?.map test).getD false then embedded tm test (initList tm w.tail)
      else ⟨none,(tm.initialState,false),(initList tm w.tail).stk⟩) := by
  have read : (initList tm w).stk tm.k₀=w := by simp [initList]
  have update : Function.update (initList tm w).stk tm.k₀ w.tail=(initList tm w.tail).stk := by
    funext k; by_cases e : k=tm.k₀
    · subst k; simp [initList]
    · simp [initList,e]
  let t := machine tm test
  change (some (TM2.stepAux (t.m t.main) (tm.initialState,false) (initList tm w).stk)).getD (initList t w) = _
  simp only [t,machine,TM2.stepAux,read,update,Option.getD_some]
  cases b : (w.head?.map test).getD false <;> rfl

/-- A false or missing leading bit returns the fallback before entering the simulated program. -/
theorem guarded_bit_machine (f : Bits → Bits) (M : TM2ComputableInPolyTime id id f) (fall : Bits) :
    Nonempty (TM2ComputableInPolyTime id id (choose f fall)) := by
  let tm := M.tm; let a := M.inputAlphabet; let b := M.outputAlphabet
  let t := machine tm a
  let fallback := fall.map b.symm
  let cl := MachineCleanup.machine t Prod.snd fallback
  let D := M.time+1
  let T := D+Polynomial.C (MachineCleanup.count t)*(X+D*Polynomial.C (MachineCleanup.maxPush t)+1)+1
  refine ⟨{tm:=cl
           inputAlphabet:=a
           outputAlphabet:=b
           time:=T
           outputsFun:=?_}⟩
  intro raw
  apply Classical.choice
  let w := raw.map a.symm
  have rest : w.tail=raw.tail.map a.symm := by cases raw <;> rfl
  have head : (w.head?.map a).getD false=raw.head?.getD false := by cases raw <;> simp [w]
  have one := first tm a w
  change clockTick t (initList t w)=_ at one
  rw [head] at one
  suffices h : ∃ j,j≤D.eval raw.length ∧
      let z := (clockTick t)^[j] (initList t w)
      z.l=none ∧ (if z.var.2 then z.stk t.k₁ else fallback)=(choose f fall raw).map b.symm by
    obtain ⟨j,hj,endRun,out⟩ := h
    obtain ⟨y⟩ := MachineCleanup.clean_machine_output t Prod.snd fallback j w endRun
    change TM2OutputsInTime cl w (some (if ((clockTick t)^[j] (initList t w)).var.2 then _ else _)) _ at y
    rw [out] at y
    have budget : j+MachineCleanup.count t*(w.length+j*MachineCleanup.maxPush t+1)+1≤T.eval raw.length := by
      simp [T,w,eval_add,eval_mul]; gcongr
    exact ⟨⟨⟨y.steps,y.evals_in_steps⟩,y.steps_le_m.trans budget⟩⟩
  cases tag : raw.head?.getD false with
  | false =>
    refine ⟨1,by simp [D],?_⟩
    simpa [Function.iterate_one,one,tag,choose,fallback]
  | true =>
    obtain run := M.outputsFun raw.tail
    have execution := clock_tick_of_execution tm _ _ _ run.evals_in_steps
    change (clockTick tm)^[run.steps] (initList tm (raw.tail.map a.symm))=haltList tm ((f raw.tail).map b.symm) at execution
    refine ⟨run.steps+1,?_,?_⟩
    · simp [D]; exact run.steps_le_m.trans (nat_poly_mono M.time (by cases raw <;> simp))
    · simp only [tag,ite_true] at one
      have path : (clockTick t)^[run.steps+1] (initList t w)=embedded tm a (haltList tm ((f raw.tail).map b.symm)) := by
        rw [Function.iterate_succ_apply,one]
        change (clockTick (machine tm a))^[run.steps] (embedded tm a (initList tm w.tail))=_
        rw [steps,rest,execution]
      rw [path]
      simp [embedded,choose,tag,t,machine,haltList,tm]

end GuardedMachine
end HYM072
