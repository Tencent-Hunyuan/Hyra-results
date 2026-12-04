import Formal.ReversibleVerifier
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Matrix.Basic
namespace HYM072

def matrixCoins (B : Matrix (Fin 4) (Fin 4) ℚ) (R : ℕ) (a b : Fin 4) := ⌊(2:ℚ)^R*B a b⌋₊

def checkedCoins (B : Matrix (Fin 4) (Fin 4) ℚ) (R : ℕ) : Option (CoinTable (2^R)) :=
  let c := matrixCoins B R
  if h : (∀ a b, c a b=c b a) ∧ (∀ a, ∑ b,c a b≤2^R) ∧ (∀ a, c a a%2=0) then
    some ⟨c,h.1,h.2.1,fun a => (Nat.even_iff).mpr (h.2.2 a)⟩
  else none

def conditionalPair {S : Type} {D : ℕ} (χ : S→Bool) (g : Bool × (Fin 4 × Fin D) → Bool × (Fin 4 × Fin D))
    (q : Bool × ((S × Fin 4) × Fin D)) : Bool × ((S × Fin 4) × Fin D) :=
  let s := q.2.1.1
  let p := (q.1,q.2.1.2,q.2.2)
  let r := if χ s then g p else p
  (r.1,(s,r.2.1),r.2.2)
end HYM072
