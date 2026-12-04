import Formal.Pin
namespace HYM072
noncomputable def ancillaA : Matrix Bool Bool ℂ :=
  fun x y => if x=y then ((3/4*spinSign x : ℝ) : ℂ) else -1
noncomputable def ancillaZ : Matrix Bool Bool ℂ := Matrix.diagonal fun x => (spinSign x : ℂ)
noncomputable def ancillaGround : Bool → ℂ := fun x => if x then 2 else 1
noncomputable def ancillaExcited : Bool → ℂ := fun x => if x then -1 else 2
noncomputable def cancelField (z : Bool) (W v : ℝ) : Matrix Bool Bool ℂ :=
  W • (ancillaA+(5/4:ℝ) • 1) + (spinSign z*v) • (ancillaZ+(3/5:ℝ) • 1)
def commonPinWeight (m : ℕ) (B ε : ℚ) : ℕ :=
  ⌈((4/5)^2*m*B^2/ε+(6/5)*B)/(2*(5/4))⌉₊
end HYM072
