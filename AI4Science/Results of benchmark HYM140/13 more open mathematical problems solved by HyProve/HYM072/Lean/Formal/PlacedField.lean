import Formal.AttachPort
namespace HYM072
open Matrix
open scoped Kronecker
/-- Lift the old work operator across a new register of isolated fresh qubits. -/
noncomputable def extendOld {W : Type*} (n : ℕ) (Y : Matrix (Spin W) (Spin W) ℂ) :
    Matrix (Spin (W ⊕ Fin n)) (Spin (W ⊕ Fin n)) ℂ :=
  (Y ⊗ₖ (1 : QMatrix n)).submatrix (Equiv.sumArrowEquivProdArrow W (Fin n) Bool)
    (Equiv.sumArrowEquivProdArrow W (Fin n) Bool)

noncomputable def placedField {W : Type*} [DecidableEq W] [Fintype W] (u : W) (G : FixedPort) :=
  (portGraphMatrix G (E:=Spin (spectators u))).submatrix (attachedCoords u G.fresh) (attachedCoords u G.fresh)
end HYM072
