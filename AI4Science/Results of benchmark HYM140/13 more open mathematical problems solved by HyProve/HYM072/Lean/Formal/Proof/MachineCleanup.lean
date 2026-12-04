import Formal.MachineCleanup
import Formal.Proof.TimedMachine
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace MachineCleanup
open Turing

private theorem seq_run (tm : FinTM2) {s t u : tm.Cfg} {i j : ℕ}
    (a : Run tm s i t) (b : Run tm t j u) : Run tm s (i+j) u := by
  unfold Run at *; rw [Nat.add_comm,Function.iterate_add_apply,a,b]

private theorem push_bound (tm : FinTM2) (p : tm.Stmt) (v : tm.σ) (ts : ∀ k,List (tm.Γ k)) (i : tm.K) :
    ((TM2.stepAux p v ts).stk i).length≤(ts i).length+pushes tm p := by
  induction p generalizing v ts with
  | push k f p ih =>
    apply (ih _ _).trans
    by_cases e : i=k
    · subst i; simp [pushes]; omega
    · simp [pushes,Function.update_of_ne e]
  | pop k f p ih =>
    apply (ih _ _).trans
    by_cases e : i=k
    · subst i; simp [pushes]
    · simp [pushes,Function.update_of_ne e]
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q a b =>
    cases h : f v <;> simp only [TM2.stepAux,h,Bool.cond_true,Bool.cond_false,pushes]
    · exact (b _ _).trans (by omega)
    · exact (a _ _).trans (by omega)
  | goto | halt => simp [TM2.stepAux,pushes]

theorem bounded_stack_growth (tm : FinTM2) (w : List (tm.Γ tm.k₀)) (T : ℕ) (k : tm.K) :
    (((clockTick tm)^[T] (initList tm w)).stk k).length ≤ w.length+T*maxPush tm := by
  letI := tm.ΛFin
  induction T with
  | zero =>
    simp only [Function.iterate_zero,Function.id_def,Nat.zero_mul,Nat.add_zero,initList]
    by_cases e : k=tm.k₀
    · subst k; simp
    · simp [e]
  | succ T ih =>
    rw [Function.iterate_succ_apply']
    generalize e : (clockTick tm)^[T] (initList tm w)=c at *
    cases c with | mk l v s =>
      cases l with
      | none =>
        change (s k).length≤_
        exact ih.trans (by rw [Nat.succ_mul]; omega)
      | some l =>
        have step := push_bound tm (tm.m l) v s k
        have bound : pushes tm (tm.m l)≤maxPush tm :=
          Finset.le_sup (s:=Finset.univ) (f:=fun j => pushes tm (tm.m j)) (Finset.mem_univ l)
        change ((TM2.stepAux (tm.m l) v s).stk k).length≤_
        change (s k).length≤w.length+T*maxPush tm at ih
        rw [Nat.succ_mul]; omega

private theorem redirect_eval (tm : FinTM2) (p : tm.Stmt) (v : tm.σ) (s : ∀ k,List (tm.Γ k)) :
    TM2.stepAux (redirect tm p) (v,false) s=copyCfg tm (TM2.stepAux p v s) := by
  induction p generalizing s v with
  | push _ _ _ ih | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih => exact ih _ _
  | branch f p q hp hq => cases e : f v <;> simp [redirect,TM2.stepAux,e,hp,hq]
  | goto | halt => rfl

private theorem replay (tm : FinTM2) (keep : tm.σ → Bool) (fallback : List (tm.Γ tm.k₁)) (T : ℕ) (s : tm.Cfg) :
    ∃ j,j≤T ∧ Run (machine tm keep fallback) (copyCfg tm s) j (copyCfg tm ((clockTick tm)^[T] s)) := by
  induction T generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ T ih =>
    rcases s with ⟨l,v,ts⟩
    cases l with
    | none =>
      have idle : clockTick tm ⟨none,v,ts⟩=⟨none,v,ts⟩ := rfl
      rw [Function.iterate_fixed idle]; exact ⟨0,by omega,rfl⟩
    | some l =>
      let s : tm.Cfg := ⟨some l,v,ts⟩
      have single : Run (machine tm keep fallback) (copyCfg tm s) 1 (copyCfg tm (clockTick tm s)) := by
        change some (TM2.stepAux (redirect tm (tm.m l)) (v,false) ts) = _
        rw [redirect_eval]; rfl
      obtain ⟨j,hj,run⟩ := ih (clockTick tm s)
      rw [Function.iterate_succ_apply]
      exact ⟨1+j,by omega,seq_run _ single run⟩

private theorem drop_stack (tm : FinTM2) (keep : tm.σ → Bool) (fall : List (tm.Γ tm.k₁))
    (i : Fin (count tm)) (v : tm.σ) (ts : ∀ k,List (tm.Γ k)) (b : Bool)
    (erase : (order tm).symm i≠tm.k₁ ∨ keep v=false) (xs : List (tm.Γ ((order tm).symm i))) :
    Run (machine tm keep fall) (cleanCfg tm i.succ v b (Function.update ts ((order tm).symm i) xs))
      (xs.length+1) (cleanCfg tm i.castSucc v false (Function.update ts ((order tm).symm i) [])) := by
  let k := (order tm).symm i
  have execute (x : List (tm.Γ k)) (b : Bool) :
      Run (machine tm keep fall) (cleanCfg tm i.succ v b (Function.update ts k x)) 1
        (cleanCfg tm (if x.isEmpty then i.castSucc else i.succ) v x.head?.isSome (Function.update ts k x.tail)) := by
    change some (TM2.stepAux (cleanup tm keep fall i.succ) (v,b) (Function.update ts k x))=_
    have idx : (⟨i.succ.val-1,by simp⟩ : Fin (count tm))=i := Fin.ext (by simp)
    simp only [cleanup,Fin.val_succ,Nat.add_one_ne_zero,↓reduceDIte,Nat.add_one_sub_one] 
    change (some (TM2.stepAux (if k=tm.k₁ then _ else _) (v,b) (Function.update ts k x)))=_
    cases x with
    | nil => rcases erase with ne|no <;> simp [k] at * <;> split_ifs <;> simp_all [TM2.stepAux,cleanCfg,Function.comp_def,k]
    | cons a tail => rcases erase with ne|no <;> simp [k] at * <;> split_ifs <;> simp_all [TM2.stepAux,cleanCfg,Function.comp_def,k]
  induction xs generalizing b with
  | nil => exact execute [] b
  | cons a xs ih =>
    have run := seq_run _ (execute (a::xs) b) (ih true)
    simpa only [List.length_cons,Nat.add_comm 1] using run

private theorem clear_slots (tm : FinTM2) (keep : tm.σ → Bool) (fall : List (tm.Γ tm.k₁))
    (j : Fin (count tm+1)) (v : tm.σ) (ts : ∀ k,List (tm.Γ k)) (b : Bool) (cap : ℕ)
    (small : ∀ k,(ts k).length≤cap) :
    ∃ steps b' ts', steps≤j.val*(cap+1) ∧
      Run (machine tm keep fall) (cleanCfg tm j v b ts) steps (cleanCfg tm 0 v b' ts') ∧
      ∀ k, ts' k=(if (order tm k).val<j.val ∧ ¬(k=tm.k₁ ∧ keep v=true) then [] else ts k) := by
  obtain ⟨j,hj⟩ := j
  induction j generalizing ts b with
  | zero => exact ⟨0,b,ts,by simp,rfl,fun k => by simp⟩
  | succ j ih =>
    let i : Fin (count tm) := ⟨j,by omega⟩
    let k := (order tm).symm i
    have ord : order tm k=i := Equiv.apply_symm_apply .. 
    by_cases save : k=tm.k₁ ∧ keep v=true
    · have one : Run (machine tm keep fall) (cleanCfg tm i.succ v b ts) 1 (cleanCfg tm i.castSucc v b ts) := by
        change some (TM2.stepAux (cleanup tm keep fall i.succ) (v,b) ts)=_
        simp [cleanup,TM2.stepAux,i,k] at save ⊢
        simp [save,TM2.stepAux,cleanCfg]
      obtain ⟨m,b',u,hm,run,values⟩ := ih ts b small (by omega)
      refine ⟨1+m,b',u,?_,seq_run _ one run,?_⟩
      · simp only [Nat.succ_mul,Fin.val_mk] at *; omega
      · intro a; rw [values]; by_cases h : (order tm a).val=j
        · have eq : a=k := (order tm).injective ((Fin.ext h).trans ord.symm)
          subst a; simp [save]
        · simp only [Fin.val_mk]; simp only [show ((order tm a).val<j+1) ↔ ((order tm a).val<j) by omega]
    · have erase : k≠tm.k₁ ∨ keep v=false := by cases e : keep v <;> simp_all
      have cleared := drop_stack tm keep fall i v ts b erase (ts k)
      rw [show Function.update ts ((order tm).symm i) (ts k)=ts from Function.update_eq_self ..] at cleared
      let rest := Function.update ts k []
      have low (a : tm.K) : (rest a).length≤cap := by
        by_cases h : a=k
        · subst a; simp [rest]
        · exact (show rest a=ts a from Function.update_of_ne h ..) ▸ small a
      obtain ⟨m,b',u,hm,run,values⟩ := ih rest false low (by omega)
      refine ⟨_,b',u,?_,seq_run _ cleared run,?_⟩
      · have h := small k
        change (ts k).length+1+m≤(j+1)*(cap+1); rw [Nat.succ_mul]
        simp only [Fin.val_mk] at hm; omega
      · intro a; rw [values]
        by_cases h : a=k
        · subst a; simp [ord,i,save,rest]
        · have dif : (order tm a).val≠j := fun h' => h ((order tm).injective ((Fin.ext h').trans ord.symm))
          simp only [Fin.val_mk]
          simp only [show ((order tm a).val<j+1) ↔ ((order tm a).val<j) by omega]
          simp [rest,Function.update_of_ne h]

private theorem append_eval (tm : FinTM2) (w : List (tm.Γ tm.k₁)) (p : Code tm) (v : V tm)
    (ts : ∀ k,List (tm.Γ k)) : TM2.stepAux (appendFallback tm w p) v ts =
    TM2.stepAux p v (Function.update ts tm.k₁ (w++ts tm.k₁)) := by
  induction w generalizing p with
  | nil => simp [appendFallback]
  | cons x xs ih =>
    change TM2.stepAux (appendFallback tm xs (.push tm.k₁ (fun _ => x) p)) v ts=_
    rw [ih]; simp [TM2.stepAux]

private theorem finish_cleanup (tm : FinTM2) (keep : tm.σ → Bool) (fall : List (tm.Γ tm.k₁))
    (v : tm.σ) (b : Bool) (ts u : ∀ k,List (tm.Γ k))
    (hu : ∀ k, u k=(if (order tm k).val<(first tm).val ∧ ¬(k=tm.k₁ ∧ keep v=true) then [] else ts k)) :
    Run (machine tm keep fall) (cleanCfg tm 0 v b u) 1
      (haltList (machine tm keep fall) (if keep v then ts tm.k₁ else fall)) := by
  have h (k : tm.K) : (order tm k).val<(first tm).val := (order tm k).isLt
  change some (TM2.stepAux (cleanup tm keep fall 0) (v,b) u)=_
  simp only [cleanup,Fin.val_zero,↓reduceDIte,TM2.stepAux,Function.comp_apply]
  cases kv : keep v with
  | false =>
    simp only [Bool.cond_false,append_eval,TM2.stepAux,Bool.false_eq_true,ite_false]
    congr 2; funext k
    by_cases e : k=tm.k₁
    · subst k; simp [haltList,machine,hu,h,kv]
    · simp [haltList,machine,Function.update_of_ne e,e,hu,h,kv]
  | true =>
    simp only [Bool.cond_true,TM2.stepAux,ite_true]
    congr 2; funext k
    by_cases e : k=tm.k₁
    · subst k; simp [haltList,machine,hu,h,kv]
    · simp [haltList,machine,e,hu,h,kv]

theorem clean_machine_output (tm : FinTM2) (keep : tm.σ → Bool) (fall : List (tm.Γ tm.k₁))
    (T : ℕ) (w : List (tm.Γ tm.k₀)) (halted : ((clockTick tm)^[T] (initList tm w)).l=none) :
    let z := (clockTick tm)^[T] (initList tm w)
    Nonempty (TM2OutputsInTime (machine tm keep fall) w (some (if keep z.var then z.stk tm.k₁ else fall))
      (T+count tm*(w.length+T*maxPush tm+1)+1)) := by
  let z := (clockTick tm)^[T] (initList tm w)
  obtain ⟨i,hi,beginRun⟩ := replay tm keep fall T (initList tm w)
  have enter : copyCfg tm z=cleanCfg tm (first tm) z.var false z.stk := by simp [copyCfg,cleanCfg,z,halted]
  change Run (machine tm keep fall) (initList (machine tm keep fall) w) i (copyCfg tm z) at beginRun
  rw [enter] at beginRun
  obtain ⟨j,b,u,hj,clear,values⟩ := clear_slots tm keep fall (first tm) z.var z.stk false _
    (bounded_stack_growth tm w T)
  have done := finish_cleanup tm keep fall z.var b z.stk u values
  have run := seq_run _ (seq_run _ beginRun clear) done
  exact ⟨⟨⟨_,run⟩,Nat.add_le_add_right (Nat.add_le_add hi hj) 1⟩⟩

theorem polynomial_clocked_function (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ)
    (fall : List (tm.Γ tm.k₁)) :
    Nonempty (TM2ComputableInPolyTime id id (clockedOutput tm (fun n => C*(n+1)^d) fall)) := by
  let t := TimedMachine.machine tm blank C d
  let keep : t.σ → Bool := fun v => v.1.2
  let P : Polynomial ℕ := Polynomial.C (C+2*d+4)*(Polynomial.X+1)^(d+1)
  let B : Polynomial ℕ := P+Polynomial.C (count t)*(Polynomial.X+P*Polynomial.C (maxPush t)+1)+1
  refine ⟨{ tm := machine t keep fall, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := B, outputsFun := ?_ }⟩
  intro w
  apply Classical.choice
  let e := TimedMachine.elapsed C d w.length
  let z := (clockTick t)^[e] (initList t w)
  have cert := TimedMachine.timed_machine_cutoff tm blank C d fall w
  change z.l=none ∧ (if keep z.var then z.stk t.k₁ else fall)=_ at cert
  obtain ⟨run⟩ := clean_machine_output t keep fall e w cert.1
  change TM2OutputsInTime (machine t keep fall) w (some (if keep z.var then z.stk t.k₁ else fall)) _ at run
  rw [cert.2] at run
  have le : e≤P.eval w.length := by
    simpa [P,e,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow] using TimedMachine.timed_machine_polynomial C d w.length
  have budget : e+count t*(w.length+e*maxPush t+1)+1≤B.eval w.length := by
    simp [B,Polynomial.eval_add,Polynomial.eval_mul]; gcongr
  change Nonempty (TM2OutputsInTime (machine t keep fall) (w.map id) (some ((clockedOutput tm _ fall w).map id)) _)
  simp only [List.map_id_fun,id_eq]
  exact ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans budget⟩⟩

theorem totalize_promise_machine (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ)
    (fall : List (tm.Γ tm.k₁)) (promise : List (tm.Γ tm.k₀) → Prop)
    (f : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁))
    (time : ∀ w, promise w → TM2OutputsInTime tm w (some (f w)) (C*(w.length+1)^d)) :
    ∃ g : List (tm.Γ tm.k₀) → List (tm.Γ tm.k₁),
      Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w, promise w → g w=f w := by
  exact ⟨_,polynomial_clocked_function tm blank C d fall,clocked_promise_reduction tm C d fall promise f time⟩

end MachineCleanup
end HYM072
