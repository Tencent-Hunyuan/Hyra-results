import Formal.ChainAssembly
namespace HYM072
open Matrix
open scoped Kronecker
/-- Tensoring a work operator with identity, as a linear map for summing occurrences. -/
noncomputable def workLift (W I : Type*) [DecidableEq I] :
    Matrix W W ℂ →ₗ[ℂ] Matrix (W × I) (W × I) ℂ where
  toFun A := A ⊗ₖ 1
  map_add' A B := add_kronecker A B 1
  map_smul' c A := smul_kronecker c A 1

noncomputable def workCompression {W J : Type*} [Fintype J] (U : Matrix J W ℂ) :
    Matrix J J ℂ →ₗ[ℂ] Matrix W W ℂ where
  toFun A := Uᴴ*A*U
  map_add' _ _ := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul,Matrix.smul_mul]

noncomputable def workLeak {W J : Type*} [Fintype J] [Fintype W] [DecidableEq J] (U : Matrix J W ℂ) :
    Matrix J J ℂ →ₗ[ℂ] Matrix J W ℂ where
  toFun A := (1-U*Uᴴ)*A*U
  map_add' _ _ := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul,Matrix.smul_mul]
end HYM072
