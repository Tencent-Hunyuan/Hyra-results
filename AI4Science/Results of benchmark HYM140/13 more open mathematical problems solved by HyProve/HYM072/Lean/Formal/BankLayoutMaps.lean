import Formal.FormulaFamily
import Formal.CoinTableMaps
namespace HYM072.PortableFormula
open PolynomialMaps Circuit
structure BankLayout (A : Format) (n R l : A.Val→ℕ) : Prop where
  witness : Maps A natural n
  coins : Maps A natural R
  selectors : Maps A natural l
  smallWitness : Small A n
  smallCoins : Small A R
  smallSelectors : Small A l

def addr (n R l u v k : ℕ) := if k<R then n+k else if k=R then v else if k=R+1 then u else n+R+l
def localIndex (n R u k : ℕ) := if k<n then (if k=u then R+1 else R) else if k<n+R then k-n else R+2
def affected (n R l u v k : ℕ) := if k<n then decide (k=u) || decide (k=v) else decide (k<n+R) || decide (n+R+l≤k)
def address (j : BankWire n R l) := (bankNumbering n R l j).val
end HYM072.PortableFormula
