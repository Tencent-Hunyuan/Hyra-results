import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field

namespace HYM072

/-- A matched pair s<t exchanges (1,s) with (0,t). Unmatched states are fixed. -/
def matchGate {S : Type*} [LinearOrder S] (mate : S → S) (q : Bool × S) : Bool × S :=
  if (q.1 = true ∧ q.2 < mate q.2) ∨ (q.1 = false ∧ mate q.2 < q.2) then
    (!q.1, mate q.2) else q

def toggle {S : Type*} (q : Bool × S) := (!q.1, q.2)

/-- Matrix entry of X conjugated by the permutation, compressed to output zero
    and uniform coin, written as a count. Each ordered coin transition has
    amplitude 1/D because the plus input has amplitude 1/√D on each side. -/
def compressedX {W C : Type*} [Fintype C] [DecidableEq W]
    (gate : Bool × (W × C) → Bool × (W × C)) (a b : W) : ℚ :=
  (∑ c : C, if (gate (toggle (gate (false,(b,c))))).1 = false ∧
    (gate (toggle (gate (false,(b,c))))).2.1 = a then (1 : ℚ) else 0) / Fintype.card C

/-- The matrix sandwich for the plus-output projector. Its matrix entries on the
    output bit are all 1/2; the other registers impose equality after the gate.
    The two uniform coin amplitudes contribute 1/card C. -/
def acceptanceEntry {W C : Type*} [Fintype C] [DecidableEq W] [DecidableEq C]
    (gate : Bool × (W × C) → Bool × (W × C)) (a b : W) : ℚ :=
  (∑ c : C, ∑ d : C, if (gate (false,(b,c))).2 = (gate (false,(a,d))).2
     then (1 : ℚ) else 0) / (2 * Fintype.card C)

/-- Numerators of D times the symmetric substochastic matrix in Lemma 2.6. -/
structure CoinTable (D : ℕ) where
  count : Fin 4 → Fin 4 → ℕ
  symm : ∀ a b, count a b = count b a
  fits : ∀ a, ∑ b, count a b ≤ D
  evenDiag : ∀ a, Even (count a a)

namespace CoinTable
variable {D : ℕ} (T : CoinTable D)

/-- A coin lies in one of four consecutive incidence intervals, or in unused padding. -/
abbrev Slot (a : Fin 4) :=
  (Σ b, Fin (T.count a b)) ⊕ Fin (D - ∑ b, T.count a b)

def slotCode (a : Fin 4) : T.Slot a ≃ Fin D :=
  ((finSigmaFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_sub_of_le (T.fits a)))

abbrev Stub := Σ a, T.Slot a

def code : T.Stub ≃ Fin 4 × Fin D where
  toFun s := (s.1, T.slotCode s.1 s.2)
  invFun p := ⟨p.1, (T.slotCode p.1).symm p.2⟩
  left_inv := by rintro ⟨a,z⟩; simp
  right_inv := by rintro ⟨a,z⟩; simp

def partner : T.Stub → T.Stub
  | ⟨a, .inr z⟩ => ⟨a, .inr z⟩
  | ⟨a, .inl ⟨b,i⟩⟩ =>
    if a=b then ⟨a, .inl ⟨b,i.rev⟩⟩
    else ⟨b, .inl ⟨a,i.cast (T.symm a b)⟩⟩

def mate (p : Fin 4 × Fin D) := T.code (T.partner (T.code.symm p))

def gate : Bool × (Fin 4 × Fin D) → Bool × (Fin 4 × Fin D) :=
  letI : LinearOrder (Fin 4 × Fin D) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  matchGate T.mate

end CoinTable
end HYM072
