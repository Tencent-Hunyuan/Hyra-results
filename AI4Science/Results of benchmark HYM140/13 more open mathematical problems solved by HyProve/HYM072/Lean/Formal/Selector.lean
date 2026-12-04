import Formal.Tensor
import Formal.Thresholds
namespace HYM072
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixPeak (A : Matrix ι ι ℂ) := -matrixGround (-A)
noncomputable def selectorAverage {M : ℕ} (idle : ℕ) (Γ t : ℝ)
    (H : Fin M → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((M+idle : ℝ)⁻¹) •
    (∑ i, ((1/2:ℝ) • ((1 : Matrix ι ι ℂ) +
        ((1/2+t/Γ:ℝ) • 1 - ((M:ℝ)/Γ) • H i)))) +
  ((idle:ℝ)/(M+idle)) • ((3/4:ℝ) • 1)

end HYM072
