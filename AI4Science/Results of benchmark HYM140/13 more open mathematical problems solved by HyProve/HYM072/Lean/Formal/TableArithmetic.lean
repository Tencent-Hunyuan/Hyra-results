import Formal.UniformRounding
import Formal.CoinTableMaps
namespace HYM072.PolynomialMaps
open Encoding
def approximatingValues (q : ℕ→Fin 4→Fin 4→Fraction) (k : ℕ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => (q k i j).value
def EntryAlgorithm (q : ℕ→Fin 4→Fin 4→Fraction) := ∀ i j,Maps unaryFormat fractionFormat (fun k => q k i j)
end HYM072.PolynomialMaps
