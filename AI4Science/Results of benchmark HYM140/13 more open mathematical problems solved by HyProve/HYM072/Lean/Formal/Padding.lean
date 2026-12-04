import Formal.Occurrences
import Formal.Graph
import Mathlib.Logic.Equiv.Fin.Basic
namespace HYM072
open scoped Kronecker

def Term.pad {n : ℕ} (k : ℕ) : Term n → Term (n+k)
  | .a u => .a (u.castAdd k)
  | .zz u v h => .zz (u.castAdd k) (v.castAdd k) (fun he => h (Fin.castAdd_injective n k he))

noncomputable def padMatrix {n : ℕ} (k : ℕ) (A : QMatrix n) : QMatrix (n+k) :=
  Matrix.reindex (Fin.appendEquiv n k) (Fin.appendEquiv n k) (A ⊗ₖ (1 : QMatrix k))
end HYM072
