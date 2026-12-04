import Formal.TableArithmetic
import Formal.LocalProgramMaps
namespace HYM072.PolynomialMaps
open Encoding
structure MatrixInput where
  precision : ℕ
  entries : Fin 4→Fin 4→Fraction
def MatrixInput.value (x : MatrixInput) : Matrix (Fin 4) (Fin 4) ℚ := fun i j => (x.entries i j).value
def MatrixInput.valid (x : MatrixInput) :=
  (∀ i j,x.value i j=x.value j i) ∧ (∀ j,∑ i,x.value i j≤1) ∧
  (∀ i j,∃ k : ℕ,(2:ℚ)^x.precision*x.value i j=k) ∧ (∀ i,Even (matrixCoins x.value x.precision i i))
def MatrixInput.rows (x : MatrixInput) := List.ofFn (fun k : Fin (4*4) => x.entries (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
def matrixInputFormat : Format := ⟨{x : MatrixInput // x.valid},fun x =>
  (unaryFormat.pair (sequence fractionFormat)).bits (x.val.precision,x.val.rows)⟩
end HYM072.PolynomialMaps
