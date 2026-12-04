import Formal.ControlledCircuit
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Group.Nat.Defs
namespace HYM072.Circuit
def Gate.width : Gate→ℕ
  | .flip t => t+1
  | .controlled u t => max u t+1
  | .toffoli u v t => max u (max v t)+1
instance (g : Gate) : Decidable g.Valid := by cases g <;> unfold Gate.Valid <;> infer_instance
def gateCandidates (W : ℕ) : List Gate :=
  let wires := List.range W
  wires.map Gate.flip ++ (wires.flatMap fun i => wires.map (.controlled i ·)) ++
    (wires.flatMap fun i => wires.flatMap fun j => wires.map (.toffoli i j ·))
def instructionSet (W : ℕ) := ((gateCandidates W).filter (fun g => decide g.Valid)).dedup

/-- Execute one instruction selected by read-only bits, one for each candidate. -/
def instructionSlot (scratch : ℕ) : ℕ→List Gate→List Gate
  | _,[] => []
  | base,g::gs => g.control base scratch ++ instructionSlot scratch (base+1) gs

/-- The first W wires are data. Wire W is scratch and the program begins at W+1. -/
def universalSteps (W : ℕ) : ℕ→ℕ→List Gate
  | _,0 => []
  | t,k+1 => instructionSlot W (W+1+t*(instructionSet W).length) (instructionSet W) ++ universalSteps W (t+1) k

/-- High wires contain a one-hot instruction in each timeslot; absent instructions are idle. -/
def interpreterInput (W : ℕ) (p : List Gate) (s : State) : State := fun i =>
  if i<W then s i else if i=W then false else
    let width := (instructionSet W).length
    let off := i-(W+1)
    match p[off/width]?,(instructionSet W)[off%width]? with
    | some a,some b => decide (a=b)
    | _,_ => false
end HYM072.Circuit
