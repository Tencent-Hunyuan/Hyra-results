import Formal.AntiferroWire
namespace HYM072
def signedToWeighted {n : ℕ} (p : PauliListing n) (a b : ℚ) : WeightedWire :=
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  let y := antiferroListing p d
  let th := antiferroThresholds p a b d
  pinWire y th.1 th.2 (5/4*isingBudget y)
end HYM072
