import Formal.Pauli

namespace HYM072

open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

theorem x_square (u : Fin n) : pauliX u * pauliX u = 1 := by
  sorry

theorem z_square (u : Fin n) : pauliZ u * pauliZ u = 1 := by
  sorry

theorem xz_anticommute (u : Fin n) :
    pauliX u * pauliZ u = -(pauliZ u * pauliX u) := by
  sorry

theorem a_square (u : Fin n) : localA u * localA u = (25/16 : ℂ) • 1 := by
  sorry

theorem a_hermitian (u : Fin n) : (localA u).IsHermitian := by
  sorry

theorem a_norm (u : Fin n) : ‖localA u‖ = 5/4 := by
  sorry

theorem zz_norm (u v : Fin n) : ‖localZZ u v‖ = 1 := by
  sorry

end HYM072
