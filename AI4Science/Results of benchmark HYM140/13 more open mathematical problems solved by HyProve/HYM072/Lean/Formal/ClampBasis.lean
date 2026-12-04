import Formal.MatrixBlocks
namespace HYM072
open Matrix
noncomputable def pinBasisHamiltonian {J X : Type*} [Fintype X] [DecidableEq X]
    (U V : Matrix J X ℂ) (Y : Matrix X X ℂ) (W : Matrix J J ℂ) (e Γ : ℝ) :=
  U*(Y+e • 1)*Uᴴ + V*(Y+(e+Γ) • 1)*Vᴴ + W
end HYM072
