import Formal.ClampedPort

namespace HYM072
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_edge_entry (rev i j a b : Bool) (x y : E) :
    orientedPortEdge rev E (i,(a,x)) (j,(b,y)) =
      (if rev then fixedInteraction (i,a) (j,b) else fixedInteraction (a,i) (b,j)) *
        (1 : Matrix E E ℂ) x y := by
  sorry


theorem oriented_port_compression (rev : Bool) (t : ℝ) :
    (rotationColumn (Bool × E) t false)ᴴ * orientedPortEdge rev E * rotationColumn (Bool × E) t false =
      mediatorCompression rev t ⊗ₖ (1 : Matrix E E ℂ) := by
  sorry


theorem clamped_port_energy (rev : Bool) (M t : ℝ) (pos : 0<M) (sep : 40≤2*M*(1+t^2)) :
    ∀ (Y : Matrix (Bool × E) (Bool × E) ℂ), Y.IsHermitian →
      let target := -M*(1+t^2)+matrixGround (Y+mediatorCompression rev t ⊗ₖ (1 : Matrix E E ℂ))
      0 ≤ target-matrixGround (portWithMediator E rev M t Y) ∧
      target-matrixGround (portWithMediator E rev M t Y) ≤ 100/(M*(1+t^2)) := by
  sorry

end HYM072
