import Formal.Tensor
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace HYM072
open Matrix
/-- Matrix in the eigenbasis of a two-level pin after its scalar ground offset is removed. -/
noncomputable def clampedBlocks {ι : Type*} [DecidableEq ι] (Γ : ℝ)
    (Y A B D : Matrix ι ι ℂ) := fromBlocks (Y+A) B Bᴴ (Y+D+Γ • 1)
end HYM072
