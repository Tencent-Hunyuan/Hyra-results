import Formal.ClampedPort
import Formal.PortConstruction
namespace HYM072
open Matrix
open scoped Kronecker

def swapTwo {E : Type*} : Bool × (Bool × E) ≃ Bool × (Bool × E) where
  toFun z := (z.2.1,(z.1,z.2.2))
  invFun z := (z.2.1,(z.1,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Nested clamping on the Z mediator, then the X mediator. The chosen ordering
places each mediator first while its edge is eliminated. -/
noncomputable def doublePort {E : Type*} [DecidableEq E] (M tx tz : ℝ)
    (Y : Matrix (Bool × E) (Bool × E) ℂ) :=
  portWithMediator (Bool × E) true M tz ((portWithMediator E false M tx Y).submatrix swapTwo swapTwo)

noncomputable def integerAxial (s : PortSettings) := (5/4*s.plus-11/2*s.minus : ℝ) • ancillaZ
end HYM072
