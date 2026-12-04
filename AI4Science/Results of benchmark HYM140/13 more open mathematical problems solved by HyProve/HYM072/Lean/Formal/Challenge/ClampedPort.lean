import Formal.ClampedPort

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator
variable {X E : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype E] [DecidableEq E] [Nonempty E]

theorem rotation_column_gram (t : ℝ) (s v : Bool) :
    (rotationColumn X t s)ᴴ*rotationColumn X t v = if s=v then 1 else 0 := by
  sorry


theorem rotation_complete (t : ℝ) :
    rotationColumn X t false*(rotationColumn X t false)ᴴ +
      rotationColumn X t true*(rotationColumn X t true)ᴴ = 1 := by
  sorry


theorem rotation_pin_hamiltonian (M t : ℝ) (Y : Matrix X X ℂ)
    (T : Matrix (Bool × X) (Bool × X) ℂ) :
    pinBasisHamiltonian (rotationColumn X t false) (rotationColumn X t true) Y T
      (-M*(1+t^2)) (2*M*(1+t^2)) =
      localMediatorPin M t ⊗ₖ (1 : Matrix X X ℂ) + (1 : Matrix Bool Bool ℂ) ⊗ₖ Y + T := by
  sorry

end HYM072
