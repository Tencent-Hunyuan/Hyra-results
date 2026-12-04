import Formal.UniversalCircuit
import Formal.ContainmentCertificate
namespace HYM072
open Circuit
def Circuit.Gate.rewire (f : ℕ→ℕ) : Gate→Gate
  | .flip t => .flip (f t)
  | .controlled u t => .controlled (f u) (f t)
  | .toffoli u v t => .toffoli (f u) (f v) (f t)

/-- Fixed banks of B witness and B uniform wires. The measured wire is 2B.
All original work wires are moved above it. -/
def verifierWire (B : ℕ) (v : VerifierCode) (i : ℕ) : ℕ :=
  let n := v.witnesses
  let m := n+v.coins+v.selectors
  if i<n then i else if i<m then B+(i-n) else if i=m then 2*B else 2*B+1+i
def verifierInstructions (B : ℕ) (v : VerifierCode) := v.gates.map (Gate.rewire (verifierWire B v))
def universalVerifierProgram (B : ℕ) := universalSteps (3*B+1) 0 B
def universalVerifierInput (B : ℕ) (v : VerifierCode) (s : State) := interpreterInput (3*B+1) (verifierInstructions B v) s
def universalVerifierAction (B : ℕ) (v : VerifierCode) (s : State) : BankConfig v.witnesses v.coins v.selectors :=
  decodeBank (fun j => run (universalVerifierProgram B) (universalVerifierInput B v s)
    (verifierWire B v (bankNumbering _ _ _ j).val))
end HYM072
