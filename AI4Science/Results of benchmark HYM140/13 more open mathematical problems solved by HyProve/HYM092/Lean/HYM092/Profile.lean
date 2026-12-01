module

public import HYM092.Cylinder
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Interface for the actual solution of the half-cylinder equation. The
seed alone has a nonzero residual, so it is not a value of this structure. -/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace HYM092.Cylinder

def ValidOn (T : ℝ) (J : ℝ → ℝ → Jet) : Prop :=
  ∀ t > T, ∀ θ : ℝ,
    HasDerivAt (fun u => (J u θ).val) (J t θ).dt t ∧
    HasDerivAt (fun u => (J u θ).dt) (J t θ).dtt t ∧
    HasDerivAt (fun x => (J t x).val) (J t θ).da θ ∧
    HasDerivAt (fun x => (J t x).da) (J t θ).daa θ

structure LocalProfile where
  threshold : ℝ
  one_lt : 1 < threshold
  jet : ℝ → ℝ → Jet
  valid : ValidOn threshold jet
  smooth : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => (jet z.1 z.2).val) (Ioi threshold ×ˢ univ)
  equation : ∀ t > threshold, ∀ θ, op t θ (jet t θ) = 0
  anti : ∀ t > threshold, ∀ θ, (jet t (θ + Real.pi)).val = -(jet t θ).val
  anti_dt : ∀ t > threshold, ∀ θ, (jet t (θ + Real.pi)).dt = -(jet t θ).dt
  asymptotic : ∃ C : ℝ, 0 < C ∧ ∀ t > threshold, ∀ θ,
    |(jet t θ).val - Real.cos θ| + |(jet t θ).da + Real.sin θ| + |(jet t θ).dt| ≤ C / t

def factor (t : ℝ) : ℝ := Real.exp t * t⁻¹^2
def stream (t θ : ℝ) : ℝ := 4 * Real.sin (2 * θ) / t
def streamT (t θ : ℝ) : ℝ := -4 * Real.sin (2 * θ) / t^2
def streamA (t θ : ℝ) : ℝ := 8 * Real.cos (2 * θ) / t

def physical (P : LocalProfile) (t θ : ℝ) : ℝ := factor t * (P.jet t θ).val
def physicalT (P : LocalProfile) (t θ : ℝ) : ℝ :=
  factor t * ((P.jet t θ).dt + (1 - 2/t) * (P.jet t θ).val)
def physicalA (P : LocalProfile) (t θ : ℝ) : ℝ := factor t * (P.jet t θ).da

end HYM092.Cylinder
