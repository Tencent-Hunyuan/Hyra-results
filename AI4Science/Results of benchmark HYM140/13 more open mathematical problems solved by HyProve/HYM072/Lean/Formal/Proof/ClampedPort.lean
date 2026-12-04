import Formal.ClampedPort
import Formal.Proof.LocalNorm
import Formal.Proof.ClampBasis
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator
variable {X E : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype E] [DecidableEq E] [Nonempty E]

private theorem rotation_column_dot (t : ℝ) (a b : Bool) :
    (∑ z : Bool, rotationEntry t a z * rotationEntry t b z) = if a=b then 1 else 0 := by
  have h := Real.sq_sqrt (by positivity : 0≤1+t^2)
  have pos : 0<Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  cases a <;> cases b <;> simp [rotationEntry,mediatorWeight] <;> field_simp <;> nlinarith

private theorem rotation_row_dot (t : ℝ) (a b : Bool) :
    rotationEntry t false a*rotationEntry t false b+rotationEntry t true a*rotationEntry t true b =
      if a=b then 1 else 0 := by
  have h := Real.sq_sqrt (by positivity : 0≤1+t^2)
  have pos : 0<Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  cases a <;> cases b <;> simp [rotationEntry,mediatorWeight] <;> field_simp <;> nlinarith

theorem rotation_column_gram (t : ℝ) (s v : Bool) :
    (rotationColumn X t s)ᴴ*rotationColumn X t v = if s=v then 1 else 0 := by
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  by_cases xy : x=y
  · subst y
    have h := congrArg Complex.ofReal (rotation_column_dot t s v)
    simp [rotationColumn,apply_ite,ite_mul,mul_ite,one_apply,ite_apply] 
    split_ifs at h ⊢ <;> simpa [← Complex.ofReal_mul,Fintype.sum_bool,← Complex.ofReal_add] using h
  · by_cases sv : s=v <;> simp [rotationColumn,apply_ite,ite_mul,mul_ite,one_apply,sv,xy,Ne.symm xy]

private theorem rotation_outer (t : ℝ) (s : Bool) (Y : Matrix X X ℂ) (i j : Bool) (x y : X) :
    (rotationColumn X t s * Y * (rotationColumn X t s)ᴴ) (i,x) (j,y) =
      (rotationEntry t s i:ℂ) * Y x y * (rotationEntry t s j:ℂ) := by
  simp [Matrix.mul_apply,conjTranspose_apply,rotationColumn,apply_ite,ite_mul,mul_ite,Finset.sum_mul]

theorem rotation_complete (t : ℝ) :
    rotationColumn X t false*(rotationColumn X t false)ᴴ +
      rotationColumn X t true*(rotationColumn X t true)ᴴ = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have low := rotation_outer t false (1 : Matrix X X ℂ) i j x y
  have high := rotation_outer t true (1 : Matrix X X ℂ) i j x y
  simp only [Matrix.mul_one] at low high
  rw [Matrix.add_apply,low,high]
  have h := congrArg Complex.ofReal (rotation_row_dot t i j)
  by_cases xy : x=y <;> by_cases ij : i=j <;>
    simp [one_apply,xy,ij,Prod.mk.injEq] at h ⊢ <;> exact h

private theorem rotation_diagonalizes (M t : ℝ) (i j : Bool) :
    (rotationEntry t false i:ℂ)*((-M*(1+t^2):ℝ):ℂ)*(rotationEntry t false j:ℂ)+
    (rotationEntry t true i:ℂ)*((M*(1+t^2):ℝ):ℂ)*(rotationEntry t true j:ℂ)=localMediatorPin M t i j := by
  have sq : (Real.sqrt (1+t^2):ℂ)^2=1+(t:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (by positivity : 0≤1+t^2)
  have pos : (Real.sqrt (1+t^2):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<1+t^2)).ne'
  cases i <;> cases j <;> simp [localMediatorPin,rotationEntry,mediatorWeight,spinSign]
  all_goals field_simp <;> ring_nf <;> rw [sq] <;> ring

theorem rotation_pin_hamiltonian (M t : ℝ) (Y : Matrix X X ℂ)
    (T : Matrix (Bool × X) (Bool × X) ℂ) :
    pinBasisHamiltonian (rotationColumn X t false) (rotationColumn X t true) Y T
      (-M*(1+t^2)) (2*M*(1+t^2)) =
      localMediatorPin M t ⊗ₖ (1 : Matrix X X ℂ) + (1 : Matrix Bool Bool ℂ) ⊗ₖ Y + T := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [pinBasisHamiltonian,Matrix.add_apply,rotation_outer,Matrix.smul_apply,kronecker_apply,
    Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
  have h := congrArg Complex.ofReal (rotation_row_dot t i j)
  simp only [Complex.ofReal_add,Complex.ofReal_mul] at h
  have hd := rotation_diagonalizes M t i j
  push_cast at hd ⊢
  have row : (rotationEntry t false i:ℂ)*(rotationEntry t false j:ℂ)+
      (rotationEntry t true i:ℂ)*(rotationEntry t true j:ℂ) = (1 : Matrix Bool Bool ℂ) i j := by
    by_cases ij : i=j <;> simpa [one_apply,ij] using h
  linear_combination (norm := ring_nf) (Y x y)*row + ((1 : Matrix X X ℂ) x y)*hd
end HYM072
