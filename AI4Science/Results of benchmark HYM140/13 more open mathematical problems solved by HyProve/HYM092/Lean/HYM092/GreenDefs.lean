module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Green kernels for D²+2D+1−n² on the half-cylinder. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HYM092.Cylinder

def forward (T a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in T..t, Real.exp (-a*(t-s)) * g s

def backward (a : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, Real.exp (-a*(s-t)) * g s

def greenP (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∫ s in Ioi t, forward T 2 g s)

def greenQ (T n : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(forward T (n+1) g t + backward (n-1) g t) / (2*n)

def greenQ₁ (T n : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((n+1)*forward T (n+1) g t - (n-1)*backward (n-1) g t) / (2*n)

def greenQ₂ (T n : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t - 2*greenQ₁ T n g t + (n^2-1)*greenQ T n g t

def SourceBound (T M : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici T, t^3 * |g t| ≤ M

end HYM092.Cylinder
