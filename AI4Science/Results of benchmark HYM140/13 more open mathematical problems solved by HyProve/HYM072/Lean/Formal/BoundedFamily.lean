import Formal.BooleanMaps
import Formal.ListAccess
namespace HYM072.PolynomialMaps
open Polynomial
def Small (S : Format) (f : S.Val→ℕ) := ∃ P : ℕ[X],∀ x,f x≤P.eval (S.bits x).length
abbrev familyState (A B : Format) := A.pair (natural.pair (B.pair B))
def familyAt (A B : Format) (v : A.Val→ℕ→B.Val) (x : A.Val) (j : ℕ) : (familyState A B).Val :=
  (x,j,v x (j-1),v x j)
end HYM072.PolynomialMaps
