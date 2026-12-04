import Formal.PolynomialClock
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace PolynomialClock
open Turing
private theorem appendPath {d : ℕ} {P : Port d→Code d} {a b c : Cfg d} {m n : ℕ}
    (h : Path P m a b) (k : Path P n b c) : Path P (m+n) a c := by
  induction h with
  | refl => simpa using k
  | cons h ih => simpa only [Nat.succ_add] using Path.cons (ih k)
private theorem nest_eval {d : ℕ} (p : Code d) (v : Bool) (s : Port d→List Unit) (r u : ℕ) :
    TM2.stepAux (nested p) v (pack s r u)=nestedCfg r u (TM2.stepAux p v s) := by
  have upd (s : Port d→List Unit) (k : Port d) (xs : List Unit) : Function.update (pack s r u) (Sum.inl k) xs=pack (Function.update s k xs) r u := by
    funext i; rcases i with i|i <;> simp [pack,Function.update]; split <;> simp_all
  induction p generalizing v s with
  | push k f q ih => simp only [nested,TM2.stepAux,upd]; exact ih _ _
  | pop k f q ih => simp only [nested,TM2.stepAux,upd]; exact ih _ _
  | peek k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f a b ha hb => cases h : f v <;> simp [nested,TM2.stepAux,h,ha,hb]
  | goto f => rfl
  | halt => rfl
private theorem nested_path {d C m : ℕ} {a b : Cfg d} (r u : ℕ) (p : Path (code C d) m a b) :
    Path (code C (d+1)) m (nestedCfg r u a) (nestedCfg r u b) := by
  induction p with
  | refl => exact .refl _
  | cons h ih =>
    apply Path.cons
    change Path _ _ (TM2.stepAux (nested _) _ _) _
    rw [nest_eval]; exact ih

private theorem one_emit (C w : ℕ) :
    TM2.stepAux (emit (d:=0) () C) false (tape 0 0 w)=⟨none,false,tape 0 0 (w+C)⟩ := by
  induction C generalizing w with
  | zero => rfl
  | succ C ih =>
    have eq : Function.update (tape 0 0 w) () (()::tape 0 0 w ())=tape 0 0 (w+1) := by
      funext i; cases i; simp [tape,Function.update,List.replicate_succ]
    simp only [emit,TM2.stepAux,eq,ih,Nat.succ_add,Nat.add_succ]

theorem polynomial_clock_execution (C d N w : ℕ) :
    Path (code C d) (elapsed d N) ⟨some (start d),false,tape d N w⟩
      ⟨none,false,tape d N (w+C*(N+1)^d)⟩ := by
  induction d generalizing w with
  | zero =>
    apply Path.cons
    change Path _ 0 (TM2.stepAux (emit () C) false (tape 0 0 w)) _
    rw [one_emit]; simpa only [tape,pow_zero,mul_one] using Path.refl (P:=code C 0) (⟨none,false,tape 0 N (w+C)⟩ : Cfg 0)
  | succ d ih =>
    let B := C*(N+1)^d
    let T := elapsed d N
    let P := code C (d+1)
    let reg := fun w r u => pack (tape d N w) r u
    have updR (w r u a : ℕ) : Function.update (reg w r u) (.inr false) (List.replicate a ())=reg w a u := by
      funext j; rcases j with j|b
      · simp [Function.update,reg,pack]
      · cases b <;> simp [Function.update,reg,pack]
    have updU (w r u a : ℕ) : Function.update (reg w r u) (.inr true) (List.replicate a ())=reg w r a := by
      funext j; rcases j with j|b
      · simp [Function.update,reg,pack]
      · cases b <;> simp [Function.update,reg,pack]
    have check (r u w : ℕ) : Path P (r*(T+1)+1)
        ⟨some (.inr false),false,reg w r u⟩ ⟨some (.inr true),false,reg (w+r*B) 0 (u+r)⟩ := by
      induction r generalizing w u with
      | zero =>
        simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
        apply Path.cons
        change Path P 0 ⟨some (.inr true),false,Function.update (reg w 0 u) (.inr false) (List.replicate 0 ())⟩ _
        rw [updR]; exact .refl _
      | succ r rec =>
        have nestedRun := nested_path r (u+1) (ih w)
        have next := appendPath nestedRun (rec (u+1) (w+B))
        have adjust : w+B+r*B=w+(r+1)*B := by ring
        rw [adjust] at next
        have first : TM2.stepAux (P (.inr false)) false (reg w (r+1) u)=
            nestedCfg r (u+1) ⟨some (start d),false,tape d N w⟩ := by
          change (⟨some (.inl (start d)),false,Function.update (Function.update (reg w (r+1) u) (.inr false) (List.replicate r ())) (.inr true) (()::Function.update (reg w (r+1) u) (.inr false) (List.replicate r ()) (.inr true))⟩ : Cfg (d+1))=_
          rw [updR]; change (⟨_,_,Function.update (reg w r u) (.inr true) (List.replicate (u+1) ())⟩ : Cfg (d+1))=_
          rw [updU]; rfl
        have hh := Path.cons (P:=P) (q:=.inr false) (v:=false) (s:=reg w (r+1) u) (first ▸ next)
        rw [show u+1+r=u+(r+1) by omega] at hh
        convert hh using 1 <;> try dsimp only [T,nestedCfg] <;> first | congr 2 <;> omega | ring
    have reset (r u w : ℕ) (flag : Bool) : Path P (u+1)
        ⟨some (.inr true),flag,reg w r u⟩ ⟨none,false,reg w (r+u) 0⟩ := by
      induction u generalizing r flag with
      | zero =>
        simp only [Nat.add_zero]; apply Path.cons
        change Path P 0 ⟨none,false,Function.update (reg w r 0) (.inr true) (List.replicate 0 ())⟩ _
        rw [updU]; exact .refl _
      | succ u rec =>
        have first : TM2.stepAux (P (.inr true)) flag (reg w r (u+1))=⟨some (.inr true),true,reg w (r+1) u⟩ := by
          change (⟨some (.inr true),true,Function.update (Function.update (reg w r (u+1)) (.inr true) (List.replicate u ())) (.inr false) (()::Function.update (reg w r (u+1)) (.inr true) (List.replicate u ()) (.inr false))⟩ : Cfg (d+1))=_
          rw [updU]; change (⟨_,_,Function.update (reg w r u) (.inr false) (List.replicate (r+1) ())⟩ : Cfg (d+1))=_
          rw [updR]
        apply Path.cons; rw [first]
        rw [show r+(u+1)=r+1+u by omega]; exact rec (r+1) true
    have initial := nested_path N 0 (ih w)
    have rounds := check N 0 (w+B)
    have final := reset 0 N (w+B+N*B) false
    simp only [Nat.zero_add] at rounds final
    have all := appendPath (appendPath initial rounds) final
    have count : w+B+N*B=w+C*(N+1)^(d+1) := by dsimp [B]; rw [pow_succ]; ring
    rw [count] at all
    convert all using 1 <;> try dsimp only [elapsed,T,nestedCfg,tape,reg,start] <;> first | rfl | ring

theorem polynomial_clock_time (d N : ℕ) : elapsed d N≤(2*d+1)*(N+1)^d := by
  induction d with
  | zero => simp [elapsed]
  | succ d ih =>
    rw [elapsed,pow_succ]
    have one : 1≤(N+1)^d := Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.mul_le_mul_left (N+1) ih,Nat.mul_le_mul_left (2*(N+1)) one]
end PolynomialClock
end HYM072
