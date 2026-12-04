import Formal.TensorGap

namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

theorem projector_square (v : I → ℂ) (hv : star v ⬝ᵥ v=1) : vectorProjector v*vectorProjector v=vectorProjector v := by
  sorry


theorem projector_complement_pos (v : I → ℂ) (hv : star v ⬝ᵥ v=1) :
    (1-vectorProjector v).PosSemidef := by
  sorry


theorem tensor_projector (v : I → ℂ) (w : J → ℂ) :
    vectorProjector (vectorTensor v w) = vectorProjector v ⊗ₖ vectorProjector w := by
  sorry


theorem tensor_unit_vector (v : I → ℂ) (w : J → ℂ) (hv : star v ⬝ᵥ v=1) (hw : star w ⬝ᵥ w=1) :
    star (vectorTensor v w) ⬝ᵥ vectorTensor v w=1 := by
  sorry


theorem tensor_penalty_order (A : Matrix I I ℂ) (B : Matrix J J ℂ) (v : I → ℂ) (w : J → ℂ)
    (a b L : ℝ) (hL : 0≤L) (hv : star v ⬝ᵥ v=1) (hw : star w ⬝ᵥ w=1)
    (ha : (A-a • 1-L • (1-vectorProjector v)).PosSemidef)
    (hb : (B-b • 1-L • (1-vectorProjector w)).PosSemidef) :
    (tensorSum A B-(a+b) • 1-L • (1-vectorProjector (vectorTensor v w))).PosSemidef := by
  sorry

end HYM072
