import Formal.SelectorProgram
import Formal.ReversibleVerifier
namespace HYM072
open Circuit
abbrev BankWire (n R l : ℕ) := Fin n ⊕ (Fin R ⊕ (Fin l ⊕ Fin 1))
abbrev BankConfig (n R l : ℕ) := Bool × (Spin (Fin n) × (Fin (2^l) × Fin (2^R)))

def bankNumbering (n R l : ℕ) : BankWire n R l ≃ Fin (n+(R+(l+1))) :=
  ((Equiv.refl _).sumCongr (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def bankBits (q : BankConfig n R l) : BankWire n R l→Bool
  | .inl i => q.2.1 i
  | .inr (.inl j) => q.2.2.2.val.testBit j.val
  | .inr (.inr (.inl j)) => q.2.2.1.val.testBit j.val
  | .inr (.inr (.inr _)) => q.1

def decodeBank (f : BankWire n R l→Bool) : BankConfig n R l :=
  (f (.inr (.inr (.inr 0))), fun i => f (.inl i),
    (wordFromBits (fun i => f (.inr (.inr (.inl i))))).toFin, (wordFromBits (fun j => f (.inr (.inl j)))).toFin)

def Circuit.Expr.relabel (f : ι→κ) : Expr ι→Expr κ
  | .const b => .const b
  | .input j => .input (f j)
  | .neg a => .neg (a.relabel f)
  | .bin p a b => .bin p (a.relabel f) (b.relabel f)

def localWire (e : WitnessPair (Fin n)) (R l : ℕ) (j : Fin (R+3)) : BankWire n R l :=
  if h : j.val<R then .inr (.inl ⟨j.val,h⟩)
  else if j.val=R then .inl e.second else if j.val=R+1 then .inl e.first else .inr (.inr (.inr 0))

def localConfig (e : WitnessPair (Fin n)) (q : BankConfig n R l) : CoinConfig R :=
  (q.1,pairLabelsEquiv (q.2.1 e.first,q.2.1 e.second),q.2.2.2)

def branchWire (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) : BankWire n R l → Expr (BankWire n R l)
  | .inl i => if i=e.first then (T.gateBit (rowWire R 1)).relabel (localWire e R l)
      else if i=e.second then (T.gateBit (rowWire R 0)).relabel (localWire e R l) else .input (.inl i)
  | .inr (.inl j) => (T.gateBit (coinWire R j)).relabel (localWire e R l)
  | .inr (.inr (.inl k)) => .input (.inr (.inr (.inl k)))
  | .inr (.inr (.inr _)) => (T.gateBit (outputWire R)).relabel (localWire e R l)

def branchAction (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) (q : BankConfig n R l) : BankConfig n R l :=
  let r := onPair e.first e.second e.distinct T.physicalGate (q.1,q.2.1,q.2.2.2)
  (r.1,r.2.1,q.2.2.1,r.2.2)

def bankTestBit (n R l i : ℕ) : Expr (BankWire n R l) :=
  if h : i<l then .input (.inr (.inr (.inl ⟨i,h⟩))) else .const false

def bankFormula (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n)) (C I : CoinTable (2^R))
    (l : ℕ) (j : BankWire n R l) : Expr (BankWire n R l) :=
  (List.finRange M).foldr (fun i acc => selectExpr (inInterval (bankTestBit n R l) l i.val (i.val+1))
    (branchWire (es i) C j) acc) (branchWire idle I j)

def bankProgram (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n)) (C I : CoinTable (2^R)) (l : ℕ) :=
  let e := bankNumbering n R l
  inPlace (fun j => (bankFormula es idle C I l (e.symm j)).relabel e)
end HYM072
