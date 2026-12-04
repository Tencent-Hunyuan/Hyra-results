import Formal.PlacedPort

namespace HYM072
open Matrix
open scoped Kronecker
set_option synthInstance.maxSize 4096
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_graph_decomposition (L : PortLists) (S : ℕ) :
    (graphOp fixedInteraction (portWithEdges L S)).submatrix
      (fun z : Spin (Fin 3) × Spin (PortPins L S) => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2) =
      mixOnProduct (S:=S) (3/4) (9/2) (-11/2) L.transverse.get L.positive.get L.negative.get +
        portIncident ⊗ₖ (1 : Matrix (Spin (PortPins L S)) (Spin (PortPins L S)) ℂ) := by
  sorry


theorem port_graph_with_exterior (L : PortLists) (S : ℕ) (B : ℚ) (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    let G : FixedPort := ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),B⟩
    (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)).submatrix
      (externalPortCoords L S E) (externalPortCoords L S E) =
        externalMix (mixOnProduct (S:=S) (3/4) (9/2) (-11/2) L.transverse.get L.positive.get L.negative.get)
          (portEnvironment Y) := by
  sorry


theorem port_environment_hermitian (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    (portEnvironment Y).IsHermitian := by
  sorry


theorem port_pinning_energy (s : PortSettings) (k : ℕ) (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    let ν : ℚ := 1/2^k
    let L := portLists s (2^(k+7))
    let S := portGraphScale L ν
    let C := pinOffset S L.transverse.length L.positive.length L.negative.length (3/4) (9/2) (-11/2)
    let G := assemblePort s k
    let target := C+matrixGround (portNominalSystem L Y)
    target-(ν:ℝ) ≤ matrixGround (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)) ∧
      matrixGround (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)) ≤ target := by
  sorry

end HYM072
