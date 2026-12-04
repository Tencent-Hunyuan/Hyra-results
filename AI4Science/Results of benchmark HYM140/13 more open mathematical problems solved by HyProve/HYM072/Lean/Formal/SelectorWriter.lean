import Formal.BankLayoutMaps
import Formal.LocalProgramMaps
namespace HYM072.PortableFormula
open PolynomialMaps
def edgeIndex {M : A→ℕ} (positive : ∀ x,0<M x) (x : A) (i : ℕ) : Fin (M x) := ⟨i%M x,Nat.mod_lt _ (positive x)⟩
end HYM072.PortableFormula
