import Formal.Sectors
import Formal.Pauli
import Formal.TransversePin
import Formal.Graph
namespace HYM072
open Matrix
open scoped Kronecker

def flipAll (n : ℕ) : Equiv.Perm (Config n) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv _ := by funext i; simp
  right_inv _ := by funext i; simp

noncomputable def timEven {n : ℕ} (J : Fin n → Fin n → ℝ) (t : Fin n → ℝ) : QMatrix n :=
  (∑ u, ∑ v, if u<v then J u v • localZZ u v else 0) + ∑ u, t u • pauliX u

noncomputable def timLongitudinal {n : ℕ} (g : Fin n → ℝ) : QMatrix n :=
  ∑ u, g u • pauliZ u

/-- First tensor factor is the new spin. It has no transverse field. -/
noncomputable def anchoredTIM {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ timEven J t + ∑ u, g u • (ancillaZ ⊗ₖ pauliZ u)
end HYM072
