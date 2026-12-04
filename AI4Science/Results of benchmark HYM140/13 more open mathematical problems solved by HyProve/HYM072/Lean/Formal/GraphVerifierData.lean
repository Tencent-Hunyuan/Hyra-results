import Formal.ContainmentScales
import Formal.GraphRows
import Formal.Chain
namespace HYM072
open Matrix
def pairLabelsEquiv : (Bool×Bool) ≃ Fin 4 where
  toFun p := pairIndex p.1 p.2
  invFun i := (dBit i,cBit i)
  left_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide
  right_inv := by intro i; fin_cases i <;> decide

noncomputable def interactionOf (H : Matrix (Fin 4) (Fin 4) ℝ) : Interaction :=
  fun a b => (H (pairLabelsEquiv a) (pairLabelsEquiv b):ℂ)

def roundedEntries (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (u : ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun a b => valueDyadic u (approximateNumerator approx u a b)

def tableForEdge (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (N M K : ℕ) (a b : ℚ) :=
  let r := gammaExponent N K
  let u := entryPrecision N M K (b-a)
  let v := midpointPrecision (b-a)
  let t := nearestNumerator v ((a+b)/2)
  checkedCoins (selectLocal M r u v t (approximateNumerator approx u)) (coinPrecision r u v)
end HYM072
