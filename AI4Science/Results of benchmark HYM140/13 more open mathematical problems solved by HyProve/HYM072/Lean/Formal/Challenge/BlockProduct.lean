import Formal.BlockProduct

namespace HYM072
namespace IsingBlock
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

theorem encoded_blocks_isometry : (allCode I)ᴴ*allCode I=1 := by
  sorry


theorem separate_field_terms (i j : I) (ne : i≠j) :
    (allCode I)ᴴ*atSite i field*atSite j field*allCode I=0 := by
  sorry


theorem one_excitation_energy (μ : I → ℂ) : totalPin I*totalField μ*allCode I=totalField μ*allCode I := by
  sorry


theorem global_second_order (μ : I → ℂ) :
    (allCode I)ᴴ*totalField μ*(totalPin I*totalField μ*allCode I) =
      ∑ i : I,(μ i)^2 • atSite i ((2:ℂ) • (1-Z)) := by
  sorry

end IsingBlock
end HYM072
