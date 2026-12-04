import Formal.TensorGap
import Formal.Proof.FibreOrder
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

theorem projector_square (v : I → ℂ) (hv : star v ⬝ᵥ v=1) : vectorProjector v*vectorProjector v=vectorProjector v := by
  ext i j
  change (∑ k, (v i*star (v k))*(v k*star (v j))) = v i*star (v j)
  calc
    _ = v i*(star v ⬝ᵥ v)*star (v j) := by simp [dotProduct,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    _ = _ := by rw [hv,mul_one]

theorem projector_complement_pos (v : I → ℂ) (hv : star v ⬝ᵥ v=1) :
    (1-vectorProjector v).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1-vectorProjector v)
  simpa [conjTranspose_sub,(projector_hermitian v).eq,sub_mul,mul_sub,projector_square v hv] using h

theorem tensor_projector (v : I → ℂ) (w : J → ℂ) :
    vectorProjector (vectorTensor v w) = vectorProjector v ⊗ₖ vectorProjector w := by
  ext i j; simp [vectorProjector,vecMulVec,vectorTensor,kronecker_apply]; ring

theorem tensor_unit_vector (v : I → ℂ) (w : J → ℂ) (hv : star v ⬝ᵥ v=1) (hw : star w ⬝ᵥ w=1) :
    star (vectorTensor v w) ⬝ᵥ vectorTensor v w=1 := by
  calc
    _ = (star v ⬝ᵥ v)*(star w ⬝ᵥ w) := by
      simp only [dotProduct,Fintype.sum_prod_type,vectorTensor,Pi.star_apply,star_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm (s:= (Finset.univ : Finset J))]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    _ = 1 := by rw [hv,hw,mul_one]

theorem tensor_penalty_order (A : Matrix I I ℂ) (B : Matrix J J ℂ) (v : I → ℂ) (w : J → ℂ)
    (a b L : ℝ) (hL : 0≤L) (hv : star v ⬝ᵥ v=1) (hw : star w ⬝ᵥ w=1)
    (ha : (A-a • 1-L • (1-vectorProjector v)).PosSemidef)
    (hb : (B-b • 1-L • (1-vectorProjector w)).PosSemidef) :
    (tensorSum A B-(a+b) • 1-L • (1-vectorProjector (vectorTensor v w))).PosSemidef := by
  have h₁ := ha.kronecker (PosSemidef.one (n:=J) (R:=ℂ))
  have h₂ := (PosSemidef.one (n:=I) (R:=ℂ)).kronecker hb
  have h₃ := ((projector_complement_pos v hv).kronecker (projector_complement_pos w hw)).smul hL
  convert (h₁.add h₂).add h₃ using 1
  rw [tensor_projector]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [tensorSum,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,one_apply,Prod.mk.injEq,kronecker_apply,Complex.real_smul]
  by_cases ik : i=k <;> by_cases jl : j=l <;> simp [ik,jl] <;> ring
end HYM072
