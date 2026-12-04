import Formal.AntiferroWire

namespace HYM072
open Matrix
open scoped Kronecker

theorem antiferromagnetic_coordinates {n : ℕ} (p : PauliListing n) (d : ℕ) :
    splitMatrix n p.bonds.length ((antiferroListing p d).matrixWith negativeX) =
      isingPhysical ((positiveCore p).matrixWith negativeX) (fun i => (negativeWeight p i:ℝ)) d
        (fun i => (p.bonds.get i).2.first) (fun i => (p.bonds.get i).2.second) := by
  sorry


theorem antiferromagnetic_listing_transfer {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b)
    (fields : ∀ z∈p.fields,0≤z.1) :
    let d := signedScale p.bonds.length (isingBudget p) (b-a)
    let y := antiferroListing p d
    let th := antiferroThresholds p a b d
    let E := matrixGround (p.matrixWith negativeX)
    let H := matrixGround (y.matrixWith negativeX)
    y.nonnegative ∧ |H-(E-(antiferroShift p d:ℝ))|≤((b-a:ℚ):ℝ)/4 ∧
    (E≤a → H≤th.1) ∧ ((b:ℝ)≤E → (th.2:ℝ)≤H) ∧ th.2-th.1=(b-a)/2 := by
  sorry

end HYM072
