module

public import Mathlib

@[expose] public section

/-!
The original two-source uniqueness question. The product topology on `ℝ × ℝ`
is the ordinary topology of the Euclidean plane. Unit directions are specified
by their Euclidean squared length, independently of the product norm.
This file imports no part of the proposed construction or proof.
-/

noncomputable section

open Set MeasureTheory
open scoped Real

namespace HYM034.Foundation

abbrev Plane := ℝ × ℝ

/-- The nonempty-interior condition is part of the original problem. -/
def IsPlanarConvexBody (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

def IsUnitDirection (u : Plane) : Prop := u.1 ^ 2 + u.2 ^ 2 = 1

def angleDirection (θ : ℝ) : Plane := (Real.cos θ, Real.sin θ)

/-- The entire source line, not merely the segment between the sources. -/
def sourceLine (p₁ p₂ : Plane) : Set Plane :=
  Set.range fun t : ℝ => p₁ + t • (p₂ - p₁)

/-- Ray length, defined using the actual real Lebesgue integral. -/
def directedXRay (K : Set Plane) (p u : Plane) : ℝ :=
  ∫ t in Ici (0 : ℝ), K.indicator (fun _ => (1 : ℝ)) (p + t • u)

/-- Equality for arc-length almost every direction on the unit circle,
expressed through its standard angular parametrization. -/
def SameDirectedXRayAE (K L : Set Plane) (p : Plane) : Prop :=
  ∀ᵐ θ ∂(volume.restrict (Ico (0 : ℝ) (2 * Real.pi))),
    directedXRay K p (angleDirection θ) = directedXRay L p (angleDirection θ)

def SameDirectedXRay (K L : Set Plane) (p : Plane) : Prop :=
  ∀ u : Plane, IsUnitDirection u → directedXRay K p u = directedXRay L p u

/-- The precise universal uniqueness assertion being refuted. -/
def Conjecture : Prop :=
  ∀ (K L : Set Plane) (p₁ p₂ : Plane),
    IsPlanarConvexBody K → IsPlanarConvexBody L → p₁ ≠ p₂ →
    Disjoint (sourceLine p₁ p₂) K →
    SameDirectedXRayAE K L p₁ → SameDirectedXRayAE K L p₂ → L = K

/-- The submitted proof constructs a stronger, pointwise counterexample with
both bodies disjoint from the entire source line. -/
def Counterexample : Prop :=
  ∃ (K L : Set Plane) (p₁ p₂ : Plane),
    IsPlanarConvexBody K ∧ IsPlanarConvexBody L ∧ p₁ ≠ p₂ ∧ K ≠ L ∧
    Disjoint (sourceLine p₁ p₂) K ∧ Disjoint (sourceLine p₁ p₂) L ∧
    SameDirectedXRay K L p₁ ∧ SameDirectedXRay K L p₂

end HYM034.Foundation
