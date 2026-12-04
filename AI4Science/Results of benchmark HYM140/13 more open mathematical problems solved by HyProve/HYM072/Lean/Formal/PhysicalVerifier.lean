import Formal.VerifierPadding

namespace HYM072
open Circuit
abbrev IdleWitness (B : ℕ) (v : VerifierCode) := { i : Fin B // v.witnesses ≤ i.val }
abbrev IdleCoin (B : ℕ) (v : VerifierCode) := { i : Fin B // v.coins+v.selectors ≤ i.val }

def paddedInput (B : ℕ) (v : VerifierCode) (q : BankConfig v.witnesses v.coins v.selectors)
    (w : IdleWitness B v → Bool) (c : IdleCoin B v → Bool) : State := fun i =>
  if h : i<B then
    if idle : v.witnesses ≤ i then w ⟨⟨i,h⟩,idle⟩ else bankInitial q i
  else if h' : i<2*B then
    if idle : v.coins+v.selectors ≤ i-B then c ⟨⟨i-B,by omega⟩,idle⟩
    else bankInitial q (v.witnesses+(i-B))
  else if i=2*B then q.1 else false

abbrev PaddedConfig (B : ℕ) (v : VerifierCode) :=
  Bool × ((Spin (Fin v.witnesses) × (IdleWitness B v → Bool)) ×
    ((Fin (2^v.selectors) × Fin (2^v.coins)) × (IdleCoin B v → Bool)))

def physicalPaddedAction (B : ℕ) (v : VerifierCode) (input : PaddedConfig B v) : PaddedConfig B v :=
  let q : BankConfig v.witnesses v.coins v.selectors := (input.1,input.2.1.1,input.2.2.1)
  let state := paddedInput B v q input.2.1.2 input.2.2.2
  let y := run (universalVerifierProgram B) (universalVerifierInput B v state)
  let r := decodeBank (fun j => y (verifierWire B v (bankNumbering _ _ _ j).val))
  (r.1,(r.2.1,fun i => y i.val.val),(r.2.2,fun i => y (B+i.val.val)))

end HYM072
