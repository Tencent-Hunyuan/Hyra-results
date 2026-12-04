import Formal.PortCoordinates

namespace HYM072
open Matrix
open scoped Kronecker
set_option synthInstance.maxSize 4096
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_assignment_centre (L : PortLists) (S : ℕ) (x : Spin (Fin 3)) (a : Spin (PortPins L S)) :
    portAssignment L S x a (.inl ()) = x 0 := by
  sorry


theorem fresh_assignment_iff (L : PortLists) (S : ℕ) (x y : Spin (Fin 3)) (a b : Spin (PortPins L S)) :
    (fun j => portAssignment L S x a (.inr j)) = (fun j => portAssignment L S y b (.inr j)) ↔
      x 1=y 1 ∧ x 2=y 2 ∧ a=b := by
  sorry


theorem placed_port_scalar (L : PortLists) (S : ℕ) (B : ℚ) (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    let G : FixedPort := ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),B⟩
    (Y ⊗ₖ (1 : QMatrix G.fresh)).submatrix (externalPortCoords L S E) (externalPortCoords L S E) =
      (portCentre Y) ⊗ₖ (1 : Matrix (Spin (PortPins L S)) (Spin (PortPins L S)) ℂ) := by
  sorry


theorem placed_port_graph (L : PortLists) (S : ℕ) (B : ℚ) :
    let G : FixedPort := ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),B⟩
    (portGraphMatrix G (E:=E)).submatrix (externalPortCoords L S E) (externalPortCoords L S E) =
      extendPin E ((graphOp fixedInteraction (portWithEdges L S)).submatrix
        (fun z : Spin (Fin 3) × Spin (PortPins L S) => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2)) := by
  sorry

end HYM072
