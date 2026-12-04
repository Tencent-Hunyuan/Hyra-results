import Formal.IsingBlock
import Mathlib.Tactic
namespace HYM072
namespace IsingBlock
open Matrix
open scoped Kronecker

private theorem square_root : ((Real.sqrt 2:ℝ):ℂ)^2=2 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

local macro "block_entries" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [code,pin,endpoint,field,X,Z,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,
      Matrix.one_apply,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul,Complex.star_def] <;>
    ring_nf <;> norm_num [square_root]))

theorem penalty_code_space : codeᴴ*code=1 ∧ code*codeᴴ=1-pin ∧ pin*code=0 ∧ pin*pin=pin := by
  refine ⟨?_,?_,?_,?_⟩ <;> block_entries

theorem compress_endpoint (second : Bool) : codeᴴ*endpoint second*code=if second then -X else X := by
  cases second <;> block_entries

theorem block_transverse_excitation : codeᴴ*field*code=0 ∧ pin*field*code=field*code ∧
    codeᴴ*field*pin*field*code=(2:ℂ) • (1-Z) := by
  refine ⟨?_,?_,?_⟩ <;> block_entries

theorem second_order_field (f : ℝ) (hf : 0≤f) :
    let μ := Real.sqrt (f/2)
    Neg.neg ((μ:ℂ)^2) • (codeᴴ*field*pin*field*code) = -(f:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)+(f:ℂ) • Z := by
  dsimp only; rw [block_transverse_excitation.2.2,smul_smul]
  have h : ((Real.sqrt (f/2):ℝ):ℂ)^2=(f:ℂ)/2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity : 0≤f/2)]; push_cast; rfl
  rw [h,show -(↑f/2:ℂ)*2= -(f:ℂ) by ring,smul_sub]; simp [neg_smul,sub_eq_add_neg]

theorem distinct_block_compression (a b : Bool) :
    (code ⊗ₖ code)ᴴ*(endpoint a ⊗ₖ endpoint b)*(code ⊗ₖ code) =
      ((if a then -X else X) ⊗ₖ (if b then -X else X)) ∧
    (code ⊗ₖ code)ᴴ*(field ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ))*
      (pin ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ))*
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ field)*(code ⊗ₖ code)=0 := by
  constructor
  · simp only [conjTranspose_kronecker,← mul_kronecker_mul,compress_endpoint]
  · simp only [conjTranspose_kronecker,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,block_transverse_excitation.1,
      kronecker_zero]

end IsingBlock
end HYM072
