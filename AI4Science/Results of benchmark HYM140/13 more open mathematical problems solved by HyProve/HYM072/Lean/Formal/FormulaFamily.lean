import Formal.ExpressionMaps
import Formal.BoundedFamily
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
def weight (e : Expr ℕ) := e.nodes+inputBound e
def Generated (A : Format) (e : A.Val→Expr ℕ) := Maps A expression e ∧ Small A (fun x => weight (e x))
end HYM072.PortableFormula
