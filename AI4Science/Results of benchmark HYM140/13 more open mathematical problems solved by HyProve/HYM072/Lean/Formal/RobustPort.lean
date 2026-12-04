import Formal.TransversePin
import Formal.MatrixBlocks
namespace HYM072
open Matrix
open scoped Kronecker

/-- A single output of the port algorithm, independent of the external space and operator. -/
structure FixedPort where
  fresh : ℕ
  graph : OrderedGraph (Unit ⊕ Fin fresh)
  offset : ℚ

noncomputable def portGraphMatrix (G : FixedPort) {E : Type*} [DecidableEq E] :
    Matrix ((Bool × E) × Config G.fresh) ((Bool × E) × Config G.fresh) ℂ :=
  fun x y => if x.1.2 = y.1.2 then graphOp fixedInteraction G.graph
    (Sum.elim (fun _ => x.1.1) x.2) (Sum.elim (fun _ => y.1.1) y.2) else 0

/-- All finite external systems and Hermitian perturbations are quantified after
the concrete graph, its offset, the local operator and tolerance. -/
def FixedPort.Realizes (G : FixedPort) (A : Matrix Bool Bool ℂ) (ε : ℝ) : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
    (Y : Matrix (Bool × E) (Bool × E) ℂ), Y.IsHermitian →
    |matrixGround (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)) -
      ((G.offset:ℝ) + matrixGround (Y + A ⊗ₖ (1 : Matrix E E ℂ)))| ≤ ε

def emptyPort : FixedPort := ⟨0,⟨∅,by simp⟩,0⟩

noncomputable def portTarget (θ ρ : ℚ) : Matrix Bool Bool ℂ := (θ:ℝ) • ancillaA + (ρ:ℝ) • ancillaZ
end HYM072
