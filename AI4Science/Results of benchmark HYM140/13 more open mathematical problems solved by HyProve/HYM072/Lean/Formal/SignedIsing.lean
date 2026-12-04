import Formal.IsingEnergy
namespace HYM072
open Matrix
open scoped Kronecker
/-- A common integer tuning parameter. No division by a coupling strength is needed. -/
def signedScale (m : ℕ) (K g : ℚ) := max 1 ⌈8*m*K/g⌉₊
noncomputable def isingEdges {n m : ℕ} (T : QMatrix n) (f : Fin m→ℝ) (d : ℝ) (u v : Fin m→Fin n) :=
  T ⊗ₖ (1 : QMatrix m) -
  (1 : QMatrix n) ⊗ₖ (∑ i,(f i*(d^2-1)) • pauliX i) +
  ∑ i,(f i*d) • ((pauliZ (u i)+pauliZ (v i)) ⊗ₖ pauliZ i)
end HYM072
