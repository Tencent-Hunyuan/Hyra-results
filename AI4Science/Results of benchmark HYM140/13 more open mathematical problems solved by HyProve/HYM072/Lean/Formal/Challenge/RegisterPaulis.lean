import Formal.RegisterPaulis

namespace HYM072
open Matrix
open scoped Kronecker

theorem split_left_paulis {n m : ℕ} (u : Fin n) :
    splitMatrix n m (pauliX (u.castAdd m))=pauliX u ⊗ₖ (1 : QMatrix m) ∧
    splitMatrix n m (pauliZ (u.castAdd m))=pauliZ u ⊗ₖ (1 : QMatrix m) ∧
    splitMatrix n m (localA (u.castAdd m))=localA u ⊗ₖ (1 : QMatrix m) := by
  sorry


theorem split_right_paulis {n m : ℕ} (u : Fin m) :
    splitMatrix n m (pauliX (u.natAdd n))=(1 : QMatrix n) ⊗ₖ pauliX u ∧
    splitMatrix n m (pauliZ (u.natAdd n))=(1 : QMatrix n) ⊗ₖ pauliZ u ∧
    splitMatrix n m (localA (u.natAdd n))=(1 : QMatrix n) ⊗ₖ localA u := by
  sorry


theorem split_ising_couplings {n m : ℕ} (u v : Fin n) (j : Fin m) :
    splitMatrix n m (localZZ (u.castAdd m) (j.natAdd n))=pauliZ u ⊗ₖ pauliZ j ∧
    splitMatrix n m (localZZ (u.castAdd m) (v.castAdd m))=localZZ u v ⊗ₖ (1 : QMatrix m) := by
  sorry

end HYM072
