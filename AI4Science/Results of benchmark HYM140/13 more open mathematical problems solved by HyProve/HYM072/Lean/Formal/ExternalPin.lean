import Formal.SectorBlocks
namespace HYM072
open Matrix
open scoped Kronecker
def moveSpectator {W I E : Type*} (z : (W × E) × I) : (W × I) × E := ((z.1.1,z.2),z.1.2)

noncomputable def extendPin {W I : Type*} (E : Type*) [DecidableEq E] (H : Matrix (W × I) (W × I) ℂ) :=
  (H ⊗ₖ (1 : Matrix E E ℂ)).submatrix moveSpectator moveSpectator

noncomputable def externalMix {W I E : Type*} [DecidableEq E] [DecidableEq I]
    (H : Matrix (W × I) (W × I) ℂ) (Y : Matrix (W × E) (W × E) ℂ) :=
  extendPin E H + Y ⊗ₖ (1 : Matrix I I ℂ)

noncomputable def offColumn {W I : Type*} [DecidableEq I] (i : I) (H : Matrix (W × I) (W × I) ℂ) :
    Matrix (W × I) W ℂ := fun z y => if z.2=i then 0 else H z (y,i)
end HYM072
