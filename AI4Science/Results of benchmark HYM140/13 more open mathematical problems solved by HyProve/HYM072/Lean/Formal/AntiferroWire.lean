import Formal.Antiferromagnetic
namespace HYM072
def antiferroShift {n : ℕ} (p : PauliListing n) (d : ℕ) : ℚ := ∑ i, negativeWeight p i * d^2
def antiferroThresholds {n : ℕ} (p : PauliListing n) (a b : ℚ) (d : ℕ) :=
  (a-antiferroShift p d+(b-a)/4,b-antiferroShift p d-(b-a)/4)
end HYM072
