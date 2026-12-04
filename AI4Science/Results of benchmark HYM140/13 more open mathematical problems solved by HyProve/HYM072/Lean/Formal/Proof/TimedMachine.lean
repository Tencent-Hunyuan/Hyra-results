import Formal.TimedMachine
import Formal.Proof.PolynomialClock
import Formal.Proof.Clock
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Turing
namespace TimedMachine
open PolynomialClock (Port tape)

private theorem leftUpdate (tm : FinTM2) (d : ℕ) (s : ∀ k,List (tm.Γ k))
    (a : Port d→List Unit) (b : List (tm.Γ tm.k₀)) (k : tm.K) (x : List (tm.Γ k)) :
    Function.update (memory tm d s a b) (.inl k) x=memory tm d (Function.update s k x) a b := by
  funext i; rcases i with i|i
  · by_cases e : i=k
    · subst i; simp [memory,Function.update]
    · simp [memory,Function.update,e]
  · cases i <;> simp [memory,Function.update]
private theorem tickUpdate (tm : FinTM2) (d : ℕ) (s : ∀ k,List (tm.Γ k))
    (a : Port d→List Unit) (b : List (tm.Γ tm.k₀)) (k : Port d) (x : List Unit) :
    Function.update (memory tm d s a b) (tickPort tm d k) x=memory tm d s (Function.update a k x) b := by
  funext i; rcases i with i|(i|i)
  · simp [tickPort,Function.update,memory]
  · by_cases e : i=k
    · subst i; simp [tickPort,memory,Function.update]
    · simp [tickPort,memory,Function.update,e]
  · simp [tickPort,memory,Function.update]
private theorem tmpUpdate (tm : FinTM2) (d : ℕ) (s : ∀ k,List (tm.Γ k))
    (a : Port d→List Unit) (b x : List (tm.Γ tm.k₀)) :
    Function.update (memory tm d s a b) (tmp tm d) x=memory tm d s a x := by
  funext i; rcases i with i|(i|⟨⟩) <;> simp [tmp,Function.update,memory]
private theorem srcUpdate (tm : FinTM2) (d : ℕ) (w x : List (tm.Γ tm.k₀))
    (a : Port d→List Unit) (b : List (tm.Γ tm.k₀)) :
    Function.update (memory tm d (initList tm w).stk a b) (src tm d) x=
      memory tm d (initList tm x).stk a b := by
  unfold src
  rw [leftUpdate]; congr 1; funext i; by_cases h : i=tm.k₀
  · subst i; simp [initList]
  · simp [Function.update,initList,h]

private theorem bump_eval (tm : FinTM2) (d : ℕ) (ds : List (Port d)) (q : Stmt tm d) (v : V tm)
    (s : ∀ k,List (tm.Γ k)) (a : Port d→List Unit) (b : List (tm.Γ tm.k₀)) :
    TM2.stepAux (bump ds q) v (memory tm d s a b)=
      TM2.stepAux q v (memory tm d s (fun i => List.replicate (ds.count i) () ++ a i) b) := by
  induction ds generalizing a with
  | nil => simp [bump]
  | cons k ds ih =>
    change TM2.stepAux (bump ds q) v (Function.update (memory tm d s a b) (tickPort tm d k) (()::a k))=_
    rw [tickUpdate,ih]; congr 2; funext i; by_cases h : k=i
    · subst i; simp [List.count_cons, List.replicate_add,List.append_assoc]
    · simp [List.count_cons,Function.update, h,Ne.symm h]

private theorem digits_tape (d N f : ℕ) (i : Port d) :
    List.replicate ((digits d).count i) () ++ tape d N f i=tape d (N+1) f i := by
  induction d with
  | zero => simp [digits,tape]
  | succ d ih =>
    rcases i with i|b
    · simpa [digits,tape,PolynomialClock.pack,List.count_map_of_injective,Sum.inl_injective] using ih i
    · cases b <;> simp [digits,tape,PolynomialClock.pack,List.replicate_succ,List.count_eq_zero_of_not_mem]

private theorem src_read (tm : FinTM2) (d : ℕ) (w : List (tm.Γ tm.k₀))
    (a : Port d→List Unit) (b : List (tm.Γ tm.k₀)) :
    memory tm d (initList tm w).stk a b (src tm d)=w := by
  simp [src,memory,initList]
private theorem buf_read (tm : FinTM2) (d : ℕ) (s : ∀ k,List (tm.Γ k))
    (a : Port d→List Unit) (b : List (tm.Γ tm.k₀)) : memory tm d s a b (tmp tm d)=b := rfl

private theorem scan_cons (tm : FinTM2) (blank x : tm.Γ tm.k₀) (d C N : ℕ) (w b : List (tm.Γ tm.k₀)) :
    clockTick (machine tm blank C d) (startScan tm d false (x::w) b N)=startScan tm d false w (x::b) (N+1) := by
  simp only [clockTick,FinTM2.step,TM2.step,machine,prog,startScan,TM2.stepAux,src_read,buf_read,
    List.head?_cons,List.tail_cons,srcUpdate,tmpUpdate,Option.isSome_some,Option.getD_some,Bool.cond_true,bump_eval,digits_tape]
private theorem scan_empty (tm : FinTM2) (blank : tm.Γ tm.k₀) (d C N : ℕ) (b : List (tm.Γ tm.k₀)) :
    clockTick (machine tm blank C d) (startScan tm d false [] b N)=startScan tm d true [] b N := by
  simp [clockTick,FinTM2.step,TM2.step,machine,prog,startScan,TM2.stepAux,src_read,srcUpdate]
private theorem restore_cons (tm : FinTM2) (blank x : tm.Γ tm.k₀) (d C N : ℕ) (w b : List (tm.Γ tm.k₀)) :
    clockTick (machine tm blank C d) (startScan tm d true w (x::b) N)=startScan tm d true (x::w) b N := by
  simp [clockTick,FinTM2.step,TM2.step,machine,prog,startScan,TM2.stepAux,buf_read,tmpUpdate,src_read,srcUpdate]
private theorem restore_empty (tm : FinTM2) (blank : tm.Γ tm.k₀) (d C N : ℕ) (w : List (tm.Γ tm.k₀)) :
    clockTick (machine tm blank C d) (startScan tm d true w [] N)=timerCfg tm d w ⟨some (PolynomialClock.start d),false,tape d N 0⟩ := by
  simp [clockTick,FinTM2.step,TM2.step,machine,prog,startScan,TM2.stepAux,buf_read,tmpUpdate,timerCfg]

private theorem initial_scan (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ) (w : List (tm.Γ tm.k₀)) :
    initList (machine tm blank C d) w=startScan tm d false w [] 0 := by
  have empty (n : ℕ) (p : Port n) : tape n 0 0 p=[] := by
    induction n with
    | zero => rfl
    | succ n ih => rcases p with p|b; exact ih p; cases b <;> rfl
  congr 1
  change (⟨_,_,_⟩ : Cfg tm d)=⟨_,_,_⟩
  congr 1; funext i
  rcases i with i|(i|i)
  · by_cases h : i=tm.k₀
    · subst i; simp [startScan,initList,machine,memory,src]
    · simp [startScan,initList,machine,memory,src,h]
  · simp [startScan,initList,machine,memory,src,empty]
  · simp [startScan,initList,machine,memory,src]

theorem polynomial_clock_preparation (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ) (w : List (tm.Γ tm.k₀)) :
    (clockTick (machine tm blank C d))^[2*w.length+2] (initList (machine tm blank C d) w)=
      timerCfg tm d w ⟨some (PolynomialClock.start d),false,tape d w.length 0⟩ := by
  let step := clockTick (machine tm blank C d)
  have scan (x b : List (tm.Γ tm.k₀)) (N : ℕ) : step^[x.length] (startScan tm d false x b N)=
      startScan tm d false [] (x.reverse++b) (N+x.length) := by
    induction x generalizing b N with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Function.iterate_succ_apply,show step _ = _ from scan_cons tm blank x d C N xs b,ih]
      simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,List.append_assoc]
  have restore (b x : List (tm.Γ tm.k₀)) (N : ℕ) : step^[b.length] (startScan tm d true x b N)=
      startScan tm d true (b.reverse++x) [] N := by
    induction b generalizing x with
    | nil => simp
    | cons v b ih =>
      rw [List.length_cons,Function.iterate_succ_apply,show step _ = _ from restore_cons tm blank v d C N x b,ih]
      simp [List.append_assoc]
  have a := scan w [] 0
  have b := restore w.reverse [] w.length
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Nat.zero_add] at a b
  change step^[2*w.length+2] _=_
  rw [initial_scan,show 2*w.length+2=(1+w.length)+(1+w.length) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,a,Function.iterate_one,
    show step _=_ from scan_empty tm blank d C w.length w.reverse,b]
  exact restore_empty tm blank d C w.length w

private theorem timer_eval (tm : FinTM2) (d : ℕ) (w : List (tm.Γ tm.k₀))
    (q : PolynomialClock.Code d) (v : Bool) (s : Port d→List Unit) :
    TM2.stepAux (timerCode tm d q) ((tm.initialState,v),none) (memory tm d (initList tm w).stk s [])=
      timerCfg tm d w (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simp only [timerCode,TM2.stepAux,tickUpdate]; exact ih _ _
  | pop k f q ih => simp only [timerCode,TM2.stepAux,tickUpdate]; exact ih _ _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f a b ha hb => cases h : f v <;> simp [timerCode,TM2.stepAux,h,ha,hb]
  | goto f => rfl
  | halt => rfl

private theorem timer_path (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ) (w : List (tm.Γ tm.k₀))
    {t : ℕ} {a b : PolynomialClock.Cfg d} (h : PolynomialClock.Path (PolynomialClock.code C d) t a b) :
    (clockTick (machine tm blank C d))^[t] (timerCfg tm d w a)=timerCfg tm d w b := by
  induction h with
  | refl => rfl
  | @cons q v s t z h ih =>
    rw [Function.iterate_succ_apply]
    change (clockTick (machine tm blank C d))^[t] (TM2.stepAux (timerCode tm d (PolynomialClock.code C d q)) ((tm.initialState,v),none) (memory tm d (initList tm w).stk s []))=_
    rw [timer_eval]; exact ih

private theorem user_eval (tm : FinTM2) (d N f : ℕ) (p : tm.Stmt) (v : tm.σ) (s : ∀ k,List (tm.Γ k)) :
    TM2.stepAux (userCode tm d p) ((v,false),none) (memory tm d s (tape d N f) [])=
      runCfg tm d N f (TM2.stepAux p v s) := by
  induction p generalizing v s with
  | push k a p ih => simp only [userCode,TM2.stepAux,leftUpdate]; exact ih _ _
  | pop k a p ih => simp only [userCode,TM2.stepAux,leftUpdate]; exact ih _ _
  | peek k a p ih => exact ih _ _
  | load a p ih => exact ih _ _
  | branch f a b ha hb => cases h : f v <;> simp [userCode,TM2.stepAux,h,ha,hb]
  | goto a => rfl
  | halt => rfl

private theorem tape_start (d N f : ℕ) : tape d N f (PolynomialClock.start d)=List.replicate f () := by
  induction d with | zero => rfl | succ d ih => exact ih
private theorem tape_update (d N f g : ℕ) :
    Function.update (tape d N f) (PolynomialClock.start d) (List.replicate g ())=tape d N g := by
  induction d with
  | zero => funext i; cases i; simp [PolynomialClock.start,tape]
  | succ d ih =>
    funext i; rcases i with i|b
    · simpa [tape,PolynomialClock.pack,Function.update,PolynomialClock.start] using congrFun ih i
    · cases b <;> simp [tape,PolynomialClock.pack,Function.update,PolynomialClock.start]

private theorem clock_user_step (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d N f : ℕ) (c : tm.Cfg) (h : c.l.isSome) :
    clockTick (machine tm blank C d) (runCfg tm d N (f+1) c)=runCfg tm d N f (clockTick tm c) := by
  rcases c with ⟨l,v,s⟩
  obtain ⟨l,rfl⟩ := Option.isSome_iff_exists.mp h
  have read (g : ℕ) : memory tm d s (tape d N g) [] (tickPort tm d (PolynomialClock.start d))=List.replicate g () := tape_start ..
  simp only [clockTick,FinTM2.step,TM2.step,machine,prog,runCfg,TM2.stepAux,Option.map_some,read,
    Option.isNone_some,List.replicate_succ,List.tail_cons,List.head?_cons,Option.isSome_some,
    Bool.cond_true,tickUpdate,tape_update,Option.getD_some]
  apply user_eval

private theorem user_run (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d N f : ℕ) (c : tm.Cfg) (fallback : List (tm.Γ tm.k₁)) :
    let out := (clockTick (machine tm blank C d))^[f+1] (runCfg tm d N f c)
    out.l=none ∧ (if out.var.1.2 then out.stk (.inl tm.k₁) else fallback)=
      match ((clockTick tm)^[f] c).l with
      | none => ((clockTick tm)^[f] c).stk tm.k₁
      | some _ => fallback := by
  induction f generalizing c with
  | zero =>
    rcases c with ⟨l,v,s⟩; cases l with
    | none => exact ⟨rfl,rfl⟩
    | some l =>
      have read : memory tm d s (tape d N 0) [] (tickPort tm d (PolynomialClock.start d))=[] := tape_start ..
      simp [Function.iterate_one,clockTick,FinTM2.step,TM2.step,machine,prog,runCfg,TM2.stepAux,read]
  | succ f ih =>
    rcases c with ⟨l,v,s⟩
    cases l with
    | none =>
      have idle : clockTick tm ⟨none,v,s⟩=⟨none,v,s⟩ := rfl
      have halt : clockTick (machine tm blank C d) (runCfg tm d N (f+1) ⟨none,v,s⟩)=runCfg tm d N (f+1) ⟨none,v,s⟩ := rfl
      dsimp only; rw [Function.iterate_fixed idle,Function.iterate_fixed halt]; exact ⟨rfl,rfl⟩
    | some l =>
      let c : tm.Cfg := ⟨some l,v,s⟩
      have step := clock_user_step tm blank C d N f c (by rfl)
      have sim : (clockTick (machine tm blank C d))^[f+1+1] (runCfg tm d N (f+1) c) =
          (clockTick (machine tm blank C d))^[f+1] (runCfg tm d N f (clockTick tm c)) := by rw [Function.iterate_succ_apply,step]
      have orig : (clockTick tm)^[f+1] c=(clockTick tm)^[f] (clockTick tm c) := Function.iterate_succ_apply ..
      dsimp only; rw [sim,orig]; exact ih _

theorem timed_machine_cutoff (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ)
    (fallback : List (tm.Γ tm.k₁)) (w : List (tm.Γ tm.k₀)) :
    let out := (clockTick (machine tm blank C d))^[elapsed C d w.length] (initList (machine tm blank C d) w)
    out.l=none ∧ (if out.var.1.2 then out.stk (.inl tm.k₁) else fallback)=
      clockedOutput tm (fun n => C*(n+1)^d) fallback w := by
  let N := w.length
  let F := C*(N+1)^d
  let tick := clockTick (machine tm blank C d)
  have prep := polynomial_clock_preparation tm blank C d w
  have count := timer_path tm blank C d w (PolynomialClock.polynomial_clock_execution C d N 0)
  simp only [Nat.zero_add] at count
  have ready : tick^[elapsed C d N] (initList (machine tm blank C d) w)=
      tick^[F+1] (runCfg tm d N F (initList tm w)) := by
    have times : elapsed C d N=(F+1)+(PolynomialClock.elapsed d N+(2*N+2)) := by unfold elapsed F; omega
    rw [times,Function.iterate_add_apply,Function.iterate_add_apply tick (PolynomialClock.elapsed d N) (2*N+2)]
    change tick^[F+1] (tick^[PolynomialClock.elapsed d N] ((clockTick (machine tm blank C d))^[2*w.length+2] _))=_
    rw [prep,count]
    rfl
  dsimp only
  change (tick^[elapsed C d N] _).l=none ∧ _
  rw [ready]; exact user_run tm blank C d N F (initList tm w) fallback

theorem timed_machine_polynomial (C d N : ℕ) : elapsed C d N≤(C+2*d+4)*(N+1)^(d+1) := by
  have h := PolynomialClock.polynomial_clock_time d N
  have one : 1≤(N+1)^d := Nat.one_le_pow _ _ (by omega)
  have p : (N+1)^d≤(N+1)^(d+1) := by rw [pow_succ]; nlinarith
  have n : N+1≤(N+1)^(d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by omega)
  unfold elapsed
  nlinarith only [h,Nat.mul_le_mul_left (C+2*d+1) p,n,one,p]

end TimedMachine
end HYM072
