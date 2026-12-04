import Formal.IsingProduct
import Formal.GraphRows
namespace HYM072
open Matrix
open scoped Kronecker
noncomputable def isingPhysical {n m : ℕ} (work : QMatrix n) (f : Fin m→ℝ) (d : ℝ) (u v : Fin m→Fin n) :=
  work ⊗ₖ (1 : QMatrix m)+workFibres (fun x : Config n => isingSites f d (fun i => isingSign (x (u i)) (x (v i))))
noncomputable def isingLogical {n m : ℕ} (work : QMatrix n) (f : Fin m→ℝ) (u v : Fin m→Fin n) :=
  work-∑ i,f i • localZZ (u i) (v i)
end HYM072
