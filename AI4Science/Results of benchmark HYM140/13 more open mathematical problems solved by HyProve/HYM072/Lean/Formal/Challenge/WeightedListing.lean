import Formal.WeightedListing

namespace HYM072
open Matrix Encoding

theorem weighted_listing_matrix {n : ℕ} (p : PauliListing n) (a b : ℚ) :
    weightedMatrix (weightedWireTerms (p.wire a b))=p.matrixWith localA := by
  sorry


theorem pin_listing_positive {n : ℕ} (p : PauliListing n) (h : p.nonnegative) (W : ℕ) :
    (pinListing p W).nonnegative := by
  sorry

end HYM072
