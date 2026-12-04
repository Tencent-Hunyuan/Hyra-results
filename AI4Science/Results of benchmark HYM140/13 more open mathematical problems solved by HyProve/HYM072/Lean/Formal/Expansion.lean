import Formal.Wire
import Formal.Padding
import Mathlib.Data.Rat.Cast.CharZero
namespace HYM072
open Encoding
abbrev WeightedWire := WireInstance (Fraction × ℕ) (Fraction × EdgeLabel)
abbrev OccWire := WireInstance ℕ EdgeLabel

def fractionOf (r : ℚ) : Fraction :=
  ⟨decide (r.num < 0),r.num.natAbs,r.den,r.den_pos⟩

def signedNumerator (q : Fraction) : ℤ :=
  if q.negative then -(q.numerator : ℤ) else q.numerator

/-- Keep the input denominator when producing an affine rational threshold. -/
def affineThreshold (s : ℕ) (q : Fraction) (m : ℤ) : Fraction :=
  let a := s*signedNumerator q+m*q.denominator
  ⟨decide (a<0),a.natAbs,q.denominator,q.positive⟩

def validLinear (n u : ℕ) := u < n
def validPair (n : ℕ) (e : EdgeLabel) := e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

def admissibleWeights (z : WeightedWire) (N : ℕ) (rb rg : ℚ) : Bool :=
  let (n,as,zs,a,b) := z
  let g := b.value-a.value
  let w := fun q : Fraction => 0 ≤ q.value ∧ q.value ≤ rb
  decide (0 < g ∧ 8*(as.length+zs.length : ℚ) ≤ 9*N*(rb+rg)*g) &&
    as.all (fun (q,u) => decide (u < n ∧ w q)) &&
    zs.all (fun (q,u,v) => decide (u < n ∧ v < n ∧ u ≠ v ∧ w q))

def repeatedLabels {α : Type} (s : ℕ) (xs : List (Fraction × α)) : List α :=
  xs.flatMap fun (q,u) => List.replicate (repeats s q.value) u

def expandedWire (z : WeightedWire) (N : ℕ) : OccWire :=
  let (n,as,zs,a,b) := z
  let m := as.length+zs.length
  let s := occurrenceScale m (b.value-a.value)
  (max (max n N) 2,repeatedLabels s as,repeatedLabels s zs,
    affineThreshold s a m,affineThreshold s b (-(m:ℤ)))

def rawExpansion (rb rg : ℕ → ℚ) (B : ℕ) (w : Bits) : Bits :=
  let N := w.length
  let fallback : OccWire := (2,[],[],fractionOf 0,fractionOf B)
  let out := match weightedField.decode w with
    | some z => if admissibleWeights z N (rb N) (rg N) then expandedWire z N else fallback
    | none => fallback
  occField.write out

def legalOcc (z : OccWire) : Prop :=
  (∀ u ∈ z.2.1, validLinear z.1 u) ∧ (∀ e ∈ z.2.2.1, validPair z.1 e) ∧
  z.2.2.2.1.value < z.2.2.2.2.value

end HYM072
