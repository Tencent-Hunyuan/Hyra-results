import Formal.WordOracle
namespace HYM072.Circuit
def expressed (F : Fin n→Expr (Fin n)) (x : Fin n→Bool) : Fin n→Bool := fun i => (F i).eval x
end HYM072.Circuit
