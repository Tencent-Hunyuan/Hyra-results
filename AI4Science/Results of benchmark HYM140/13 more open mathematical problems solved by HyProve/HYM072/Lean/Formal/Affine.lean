import Mathlib.Data.Real.Basic

namespace HYM072

structure EnergyWindow where
  energy : ℝ
  lower : ℝ
  upper : ℝ

structure AffineEstimate where
  scale : ℝ
  offset : ℝ
  error : ℝ

def AffineEstimate.Fits (f : AffineEstimate) (a b : EnergyWindow) : Prop :=
  0 < f.scale ∧ 0 ≤ f.error ∧
  |b.energy - (f.offset + f.scale*a.energy)| ≤ f.error ∧
  b.lower = f.offset + f.scale*a.lower + f.error ∧
  b.upper = f.offset + f.scale*a.upper - f.error

def AffineEstimate.identity : AffineEstimate := ⟨1,0,0⟩

def AffineEstimate.thenStep (f g : AffineEstimate) : AffineEstimate :=
  ⟨g.scale*f.scale, g.offset+g.scale*f.offset, g.error+g.scale*f.error⟩

end HYM072
