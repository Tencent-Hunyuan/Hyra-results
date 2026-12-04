import Formal.ArithmeticKernel
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option backward.isDefEq.respectTransparency false

namespace HYM072
namespace BitArithmetic
open StackProgram

inductive WordExpr (I : Type)
  | constant (bits : List Bool)
  | input (i : I)
  | bin (op : Operation) (left right : WordExpr I)

inductive Port (I W : Type)
  | input (i : I) | output | work (w : W)
  deriving DecidableEq,Fintype

def WordExpr.workspace : WordExpr I → Type
  | .constant _ => Empty
  | .input _ => Unit
  | .bin _ p q => p.workspace ⊕ (q.workspace ⊕ MulSlot)

instance WordExpr.finiteWorkspace : (e : WordExpr I) → Fintype e.workspace
  | .constant _ => inferInstanceAs (Fintype Empty)
  | .input _ => inferInstanceAs (Fintype Unit)
  | .bin _ p q => @instFintypeSum _ _ p.finiteWorkspace (@instFintypeSum _ _ q.finiteWorkspace inferInstance)

instance WordExpr.decWorkspace : (e : WordExpr I) → DecidableEq e.workspace
  | .constant _ => inferInstanceAs (DecidableEq Empty)
  | .input _ => inferInstanceAs (DecidableEq Unit)
  | .bin _ p q => @instDecidableEqSum _ _ p.decWorkspace (@instDecidableEqSum _ _ q.decWorkspace inferInstance)

abbrev Joint (A B : Type) := A ⊕ (B ⊕ MulSlot)

def leftPorts (I A B : Type) : Allocation (Port I A) (Port I (Joint A B)) where
  slot
    | .input i => .input i
    | .output => .work (.inr (.inr .factor))
    | .work w => .work (.inl w)
  source
    | .input i => some (.input i)
    | .work (.inr (.inr .factor)) => some .output
    | .work (.inl w) => some (.work w)
    | _ => none
  lookup j k := by
    cases j with
    | output | input => cases k <;> simp [eq_comm]
    | work w =>
      rcases w with w|(w|s)
      · cases k <;> simp [eq_comm]
      · cases k <;> simp
      · cases s <;> cases k <;> simp

def rightPorts (I A B : Type) : Allocation (Port I B) (Port I (Joint A B)) where
  slot
    | .input i => .input i
    | .output => .work (.inr (.inr .digits))
    | .work w => .work (.inr (.inl w))
  source
    | .input i => some (.input i)
    | .work (.inr (.inr .digits)) => some .output
    | .work (.inr (.inl b)) => some (.work b)
    | _ => none
  lookup j k := by
    cases j with
    | output | input => cases k <;> simp [eq_comm]
    | work w =>
      rcases w with w|(w|s)
      · cases k <;> simp
      · cases k <;> simp [eq_comm]
      · cases s <;> cases k <;> simp

def arithmeticPorts (I A B : Type) : Allocation MulSlot (Port I (Joint A B)) where
  slot k := if k=.output then .output else .work (.inr (.inr k))
  source
    | .output => some .output
    | .work (.inr (.inr k)) => if k=.output then none else some k
    | _ => none
  lookup j k := by
    cases j with
    | output | input => cases k <;> simp
    | work w => rcases w with w|(w|s) <;> cases k <;> simp [eq_comm] <;> cases s <;> decide

def literalProgram (bits : List Bool) : Program (Port I W) (Control Bool) :=
  match bits with
  | [] => .op (.load (fun _ => packBit none))
  | b::xs => .seq (literalProgram xs) (.op (.push .output (fun _ => b)))

def WordExpr.program : (e : WordExpr I) → Program (Port I e.workspace) (Control Bool)
  | .constant bs => literalProgram bs
  | .input i => .seq (pour (.input i) [.work ()]) (pour (.work ()) [.input i,.output])
  | .bin op p q => .seq (p.program.allocate (leftPorts I p.workspace q.workspace))
      (.seq (q.program.allocate (rightPorts I p.workspace q.workspace)) (op.kernel.allocate (arithmeticPorts I p.workspace q.workspace)))

def WordExpr.digits : WordExpr I → (I → List Bool) → List Bool
  | .constant bs,_ => bs
  | .input i,x => x i
  | .bin op p q,x => op.result (p.digits x) (q.digits x)

def WordExpr.eval : WordExpr I → (I → ℕ) → ℕ
  | .constant bs,_ => value bs
  | .input i,v => v i
  | .bin op p q,v => op.apply (p.eval v) (q.eval v)

def bank (x : I → List Bool) (out : List Bool) : Port I W → List Bool
  | .input i => x i
  | .output => out
  | .work _ => []

noncomputable def WordExpr.bounds : WordExpr I → Polynomial ℕ × Polynomial ℕ
  | .constant bs => (Polynomial.C bs.length,Polynomial.C (bs.length+1))
  | .input _ => (Polynomial.X,9*Polynomial.X+4)
  | .bin _ p q =>
    let l := p.bounds
    let r := q.bounds
    (3*(l.1+r.1+1),l.2+r.2+600*(l.1+r.1+2)^2)

end BitArithmetic
end HYM072
