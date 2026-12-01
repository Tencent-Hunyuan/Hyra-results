import HYM080.Statement

/-! Transverse and vertical Euclidean coordinates and the physical Laplacian. -/

noncomputable section
open scoped BigOperators
namespace HYM080

abbrev PhysicalSpace (n : ℕ) := Transverse n × ℝ
abbrev TwoPointSpace (n : ℕ) := (Transverse n × Transverse n) × ℝ

def spatialAxis {n : ℕ} : Option (Fin n) → PhysicalSpace n
  | none => (0, 1)
  | some i => (PiLp.single 2 i 1, 0)

def coordinateLaplacian {n : ℕ} (v : PhysicalSpace n → ℝ) (x : PhysicalSpace n) : ℝ :=
  ∑ i : Option (Fin n), fderiv ℝ (fderiv ℝ v) x (spatialAxis i) (spatialAxis i)

end HYM080
