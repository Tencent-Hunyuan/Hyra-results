import Formal.IsingBlock

namespace HYM072
namespace IsingBlock
open Matrix
open scoped Kronecker

theorem penalty_code_space : codeᴴ*code=1 ∧ code*codeᴴ=1-pin ∧ pin*code=0 ∧ pin*pin=pin := by
  sorry


theorem compress_endpoint (second : Bool) : codeᴴ*endpoint second*code=if second then -X else X := by
  sorry


theorem block_transverse_excitation : codeᴴ*field*code=0 ∧ pin*field*code=field*code ∧
    codeᴴ*field*pin*field*code=(2:ℂ) • (1-Z) := by
  sorry


theorem second_order_field (f : ℝ) (hf : 0≤f) :
    let μ := Real.sqrt (f/2)
    Neg.neg ((μ:ℂ)^2) • (codeᴴ*field*pin*field*code) = -(f:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)+(f:ℂ) • Z := by
  sorry


theorem distinct_block_compression (a b : Bool) :
    (code ⊗ₖ code)ᴴ*(endpoint a ⊗ₖ endpoint b)*(code ⊗ₖ code) =
      ((if a then -X else X) ⊗ₖ (if b then -X else X)) ∧
    (code ⊗ₖ code)ᴴ*(field ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ))*
      (pin ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ))*
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ field)*(code ⊗ₖ code)=0 := by
  sorry

end IsingBlock
end HYM072
