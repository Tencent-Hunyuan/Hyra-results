import Formal.FramedMachine
set_option backward.isDefEq.respectTransparency false
namespace HYM072.BitStreams
open Turing
abbrev Emit := Option Bool × Option Bool
def chun (e : Emit) := e.1.toList++e.2.toList
structure Trans (S : Type) where
  next : S→Bool→S
  left : S→Bool→Emit
  right : S→Bool→Emit
def transduce (F : Trans S) (s : S) : Bits→Bits×Bits
  | [] => ([],[])
  | h::rest =>
    let z := transduce F (F.next s h) rest
    (chun (F.left s h)++z.1,chun (F.right s h)++z.2)
inductive Slot | input | left | right | output deriving DecidableEq,Fintype
inductive Phase | read | right | left deriving DecidableEq,Fintype
abbrev V (S : Type) := S×Option Bool
abbrev Code (S : Type) := TM2.Stmt (fun _ : Slot => Bool) Phase (V S)
def stash (k : Slot) (g : V S → Option Bool) (rest : Code S) : Code S :=
  .branch (fun v => (g v).isSome) (.push k (fun v => (g v).getD false) rest) rest
def emit (k : Slot) (g : V S→Emit) (rest : Code S) : Code S :=
  stash k (fun v => (g v).1) (stash k (fun v => (g v).2) rest)
def literal (w : Bits) (rest : Code S) : Code S :=
  w.foldl (fun p b => .push .output (fun _ => b) p) rest
def drain (k : Slot) (q : Phase) (stop : Code S) : Code S :=
  .pop k (fun v b => (v.1,b)) (.branch (fun v => v.2.isSome)
    (.push .output (fun v => v.2.getD false) (.load (fun v => (v.1,none)) (.goto (fun _ => q)))) stop)
def step (F : Trans S) (initial : S) (sep suffix : Bits) : Phase→Code S
  | .read => .pop .input (fun v b => (v.1,b)) (.branch (fun v => v.2.isSome)
      (emit .left (fun v => F.left v.1 (v.2.getD false)) (emit .right (fun v => F.right v.1 (v.2.getD false))
        (.load (fun v => (F.next v.1 (v.2.getD false),none)) (.goto (fun _ => .read)))))
      (literal suffix (.load (fun _ => (initial,none)) (.goto (fun _ => .right)))))
  | .right => drain .right .right (literal sep (.goto (fun _ => .left)))
  | .left => drain .left .left .halt
def machine [Fintype S] (F : Trans S) (initial : S) (sep suffix : Bits) : FinTM2 where
  K := Slot
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Phase
  main := .read
  σ := V S
  initialState := (initial,none)
  m := step F initial sep suffix
def mem (x l r o : Bits) : Slot→Bits | .input => x | .left => l | .right => r | .output => o
def cfg (q : Option Phase) (s : S) (x l r o : Bits) : TM2.Cfg (fun _ : Slot => Bool) Phase (V S) :=
  ⟨q,(s,none),mem x l r o⟩
def result (F : Trans S) (init : S) (sep suffix w : Bits) :=
  let z := transduce F init w
  z.1++sep++z.2++suffix
end HYM072.BitStreams
