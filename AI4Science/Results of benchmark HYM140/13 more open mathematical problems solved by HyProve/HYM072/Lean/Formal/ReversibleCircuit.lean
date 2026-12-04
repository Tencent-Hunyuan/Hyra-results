import Mathlib.Data.Nat.Basic
namespace HYM072
namespace Circuit
/-- Wires are numbered by natural numbers. A program touches finitely many wires. -/
abbrev State := ℕ → Bool
inductive Gate where
  | flip (target : ℕ)
  | controlled (control target : ℕ)
  | toffoli (first second target : ℕ)
  deriving DecidableEq, Repr
def Gate.target : Gate → ℕ
  | .flip t | .controlled _ t | .toffoli _ _ t => t
def Gate.trigger (s : State) : Gate → Bool
  | .flip _ => true
  | .controlled a _ => s a
  | .toffoli a b _ => s a && s b
def Gate.act (g : Gate) (s : State) : State := fun i =>
  if i=g.target then s i ^^ g.trigger s else s i
def Gate.Valid : Gate → Prop
  | .flip _ => True
  | .controlled a t => a≠t
  | .toffoli a b t => a≠t ∧ b≠t ∧ a≠b
def run : List Gate → State → State
  | [],s => s
  | g::p,s => run p (g.act s)

inductive BinOp where | conj | xor | disj deriving DecidableEq
def BinOp.apply : BinOp → Bool → Bool → Bool
  | .conj,x,y => x && y
  | .xor,x,y => x ^^ y
  | .disj,x,y => x || y

def BinOp.gates (a b t : ℕ) : BinOp → List Gate
  | .conj => [.toffoli a b t]
  | .xor => [.controlled a t,.controlled b t]
  | .disj => [.controlled a t,.controlled b t,.toffoli a b t]

inductive Expr (ι : Type) where
  | const (b : Bool)
  | input (i : ι)
  | neg (x : Expr ι)
  | bin (op : BinOp) (x y : Expr ι)

def Expr.eval (f : ι→Bool) : Expr ι→Bool
  | .const b => b
  | .input i => f i
  | .neg x => !(x.eval f)
  | .bin op x y => op.apply (x.eval f) (y.eval f)

def Expr.nodes : Expr ι → ℕ
  | .const _ | .input _ => 1
  | .neg a => 1+a.nodes
  | .bin _ a b => 1+a.nodes+b.nodes

/-- Preorder numbering reserves one clean scratch bit per formula node. -/
def Expr.compile (inputWire : ι→ℕ) (t : ℕ) : Expr ι → List Gate
  | .const b => if b then [.flip t] else []
  | .input i => [.controlled (inputWire i) t]
  | .neg a => a.compile inputWire (t+1) ++ [.controlled (t+1) t,.flip t]
  | .bin op a b => a.compile inputWire (t+1) ++ b.compile inputWire (t+1+a.nodes) ++ op.gates (t+1) (t+1+a.nodes) t

def Expr.xorInto (f : ι→ℕ) (t out : ℕ) (e : Expr ι) : List Gate :=
  let p := e.compile f t
  p ++ [.controlled t out] ++ p.reverse
end Circuit
end HYM072
