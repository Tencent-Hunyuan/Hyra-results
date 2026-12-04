import Formal.StoqMA
import Formal.ListAccess
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
/-- The input and scratch wire names can be placed in separate address spaces. -/
def compileAt (f : ι→ℕ) (w : ℕ→ℕ) (t : ℕ) : Expr ι→List Gate
  | .const b => if b then [.flip (w t)] else []
  | .input i => [.controlled (f i) (w t)]
  | .neg a => compileAt f w (t+1) a ++ [.controlled (w (t+1)) (w t),.flip (w t)]
  | .bin op a b => compileAt f w (t+1) a ++ compileAt f w (t+1+a.nodes) b ++ op.gates (w (t+1)) (w (t+1+a.nodes)) (w t)
def portable (e : Expr ℕ) := compileAt (fun i => 2*i) (fun j => 2*j+1) 0 e
def shift (d i : ℕ) := if i%2=1 then i+2*d else i
def place (src t i : ℕ) := if i%2=1 then t+i/2 else src+i/2
abbrev quad := natural.pair (natural.pair (natural.pair natural))
def gate : Format := ⟨Gate,fun g => quad.bits g.record⟩
def expression : Format := ⟨Expr ℕ,fun e => (natural.pair (sequence gate)).bits (e.nodes,portable e)⟩
end HYM072.PortableFormula
