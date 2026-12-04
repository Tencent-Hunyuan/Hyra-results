import Formal.Pin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace HYM072
/-- Distinct auxiliary vertex types, including independent labels for repeated work occurrences. -/
abbrev PinZero (S mA mP : ℕ) := Fin S ⊕ Fin mA ⊕ Fin mP
abbrev PinOne (S mN : ℕ) := Fin S ⊕ Fin mN
abbrev PinEdges (S mA mP mN : ℕ) :=
  (Fin S × Fin S) ⊕ (Fin mA × Fin S) ⊕ (Fin mP × Fin S) ⊕ (Fin S × Fin mN)

def pinEndpoints {S mA mP mN : ℕ} : PinEdges S mA mP mN →
    PinZero S mA mP × PinOne S mN
  | .inl (i,j) => (.inl i,.inl j)
  | .inr (.inl (i,j)) => (.inr (.inl i),.inl j)
  | .inr (.inr (.inl (i,j))) => (.inr (.inr i),.inl j)
  | .inr (.inr (.inr (i,j))) => (.inl i,.inr j)

def violatedPins {S mA mP mN : ℕ} (z : PinZero S mA mP → Bool)
    (o : PinOne S mN → Bool) : Finset (PinEdges S mA mP mN) :=
  Finset.univ.filter fun e => z (pinEndpoints e).1 = true ∨ o (pinEndpoints e).2 = false

end HYM072
