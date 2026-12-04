import Formal.FuelMachine
namespace HYM072
open Turing
namespace PolynomialClock
abbrev Port : ℕ→Type
  | 0 => Unit
  | d+1 => Port d ⊕ Bool
instance portDec (d : ℕ) : DecidableEq (Port d) := by induction d with | zero => exact inferInstanceAs (DecidableEq Unit) | succ d ih => exact inferInstanceAs (DecidableEq (Port d ⊕ Bool))
instance portFintype (d : ℕ) : Fintype (Port d) := by induction d with | zero => exact inferInstanceAs (Fintype Unit) | succ d ih => exact inferInstanceAs (Fintype (Port d ⊕ Bool))
abbrev Code (d : ℕ) := TM2.Stmt (fun _ : Port d => Unit) (Port d) Bool
abbrev Cfg (d : ℕ) := TM2.Cfg (fun _ : Port d => Unit) (Port d) Bool
def start : (d : ℕ)→Port d
  | 0 => ()
  | d+1 => Sum.inl (start d)
def emit {d : ℕ} (k : Port d) : ℕ→Code d
  | 0 => .halt
  | m+1 => .push k (fun _ => ()) (emit k m)
def nested {d : ℕ} : Code d→Code (d+1)
  | .push k f q => .push (.inl k) f (nested q)
  | .pop k f q => .pop (.inl k) f (nested q)
  | .peek k f q => .peek (.inl k) f (nested q)
  | .load f q => .load f (nested q)
  | .branch f a b => .branch f (nested a) (nested b)
  | .goto f => .goto (fun s => .inl (f s))
  | .halt => .goto (fun _ => .inr false)
def code (C : ℕ) : (d : ℕ)→Port d→Code d
  | 0,_ => emit () C
  | d+1,.inl q => nested (code C d q)
  | d+1,.inr false => .pop (.inr false) (fun _ t => t.isSome)
      (.branch id (.push (.inr true) (fun _ => ()) (.load (fun _ => false) (.goto (fun _ => .inl (start d)))))
        (.goto (fun _ => .inr true)))
  | _+1,.inr true => .pop (.inr true) (fun _ t => t.isSome)
      (.branch id (.push (.inr false) (fun _ => ()) (.goto (fun _ => .inr true))) .halt)

def pack {d : ℕ} (s : Port d→List Unit) (rem used : ℕ) : Port (d+1)→List Unit
  | .inl k => s k
  | .inr false => List.replicate rem ()
  | .inr true => List.replicate used ()
def tape : (d : ℕ)→ℕ→ℕ→Port d→List Unit
  | 0,_,fuel => fun _ => List.replicate fuel ()
  | d+1,N,fuel => pack (tape d N fuel) N 0
def elapsed : ℕ→ℕ→ℕ
  | 0,_ => 1
  | d+1,N => (N+1)*(elapsed d N+2)

inductive Path {d : ℕ} (P : Port d→Code d) : ℕ→Cfg d→Cfg d→Prop
  | refl (x) : Path P 0 x x
  | cons {q v s t z} : Path P t (TM2.stepAux (P q) v s) z → Path P (t+1) ⟨some q,v,s⟩ z

def nestedCfg {d : ℕ} (rem used : ℕ) (c : Cfg d) : Cfg (d+1) :=
  ⟨some (c.l.elim (.inr false) Sum.inl),c.var,pack c.stk rem used⟩
end PolynomialClock
end HYM072
