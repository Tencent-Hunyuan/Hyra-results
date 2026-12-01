module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

/-! The flat unit two-torus, its weak spatial derivatives, and the two
existence questions in HYM092. Derivatives of test functions are taken on
the periodic lift. Integrals use one fundamental square of side length one.
Space-time test functions may depend jointly on time and both coordinates. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal ContDiff

namespace HYM092

abbrev Plane := ℝ × ℝ
abbrev Torus := UnitAddCircle × UnitAddCircle
abbrev Scalar := Torus → ℝ
abbrev Velocity := Torus → Plane

def project (x : Plane) : Torus :=
  ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))

def cell : Set Plane :=
  Icc (-(1 : ℝ) / 2) (1 / 2) ×ˢ Icc (-(1 : ℝ) / 2) (1 / 2)

def cellVol : Measure Plane := volume.restrict cell
def timeVol (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)
def cylinderVol (T : ℝ) : Measure (ℝ × Plane) := (timeVol T).prod cellVol

def lift {F : Type*} (f : Torus → F) : Plane → F := f ∘ project
def liftTime {F : Type*} (f : ℝ → Torus → F) (z : ℝ × Plane) : F := f z.1 (project z.2)

def Periodic₂ (φ : Plane → ℝ) : Prop :=
  ∀ x : Plane, φ (x.1 + 1, x.2) = φ x ∧ φ (x.1, x.2 + 1) = φ x

def dx (φ : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ φ x (1, 0)
def dy (φ : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ φ x (0, 1)
def lap (φ : Plane → ℝ) (x : Plane) : ℝ := dx (dx φ) x + dy (dy φ) x

structure SpaceTest where
  val : Plane → ℝ
  smooth : ContDiff ℝ ∞ val
  periodic : Periodic₂ val

structure TimeTest (T : ℝ) where
  val : ℝ × Plane → ℝ
  smooth : ContDiff ℝ ∞ val
  periodic : ∀ t, Periodic₂ (fun x => val (t, x))
  support_time : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo 0 T ∧
    ∀ t ∉ K, ∀ x : Plane, val (t, x) = 0

def L2Scalar (v : Scalar) : Prop := MemLp (lift v) 2 cellVol
def L2Velocity (b : Velocity) : Prop :=
  MemLp (fun x => (b (project x)).1) 2 cellVol ∧
  MemLp (fun x => (b (project x)).2) 2 cellVol

def pairing (v : Scalar) (φ : Plane → ℝ) : ℝ :=
  ∫ x, v (project x) * φ x ∂cellVol

def WeakGradient (v : Scalar) (g : Velocity) : Prop :=
  ∀ φ : SpaceTest,
    pairing v (dx φ.val) = -pairing (fun x => (g x).1) φ.val ∧
    pairing v (dy φ.val) = -pairing (fun x => (g x).2) φ.val

def H1Scalar (v : Scalar) : Prop :=
  L2Scalar v ∧ ∃ g : Velocity, L2Velocity g ∧ WeakGradient v g

def DivergenceFree (b : Velocity) : Prop :=
  ∀ φ : SpaceTest,
    pairing (fun x => (b x).1) (dx φ.val) + pairing (fun x => (b x).2) (dy φ.val) = 0

/-- Pairing of the maximal distributional operator Δv − div(bv) with φ. -/
def weakOperator (b : Velocity) (v : Scalar) (φ : Plane → ℝ) : ℝ :=
  pairing v (lap φ) + pairing (fun x => v x * (b x).1) (dx φ) +
    pairing (fun x => v x * (b x).2) (dy φ)

def OperatorGraph (b : Velocity) (v f : Scalar) : Prop :=
  L2Scalar v ∧ L2Scalar f ∧ ∀ φ : SpaceTest, weakOperator b v φ.val = pairing f φ.val

def L2TimeVelocity (T : ℝ) (b : ℝ → Velocity) : Prop :=
  MemLp (fun z => (liftTime b z).1) 2 (cylinderVol T) ∧
  MemLp (fun z => (liftTime b z).2) 2 (cylinderVol T)

def LinftyTimeL2 (T : ℝ) (u : ℝ → Scalar) : Prop :=
  AEStronglyMeasurable (liftTime u) (cylinderVol T) ∧
    ∃ C : ℝ≥0, ∀ᵐ t ∂timeVol T, L2Scalar (u t) ∧ eLpNorm (lift (u t)) 2 cellVol ≤ C

/-- Square-integrability of the solution and of both of its weak spatial
derivatives on the cylinder, the usual L² in time, H¹ in space condition. -/
def L2TimeH1 (T : ℝ) (u : ℝ → Scalar) : Prop :=
  MemLp (liftTime u) 2 (cylinderVol T) ∧
    ∃ g : ℝ → Velocity, L2TimeVelocity T g ∧
      ∀ᵐ t ∂timeVol T, L2Velocity (g t) ∧ WeakGradient (u t) (g t)

def DistributionalSolution (T : ℝ) (b : ℝ → Velocity) (u : ℝ → Scalar) : Prop :=
  ∀ φ : TimeTest T,
    ∫ t, pairing (u t) (fun x => deriv (fun t' => φ.val (t', x)) t) +
      weakOperator (b t) (u t) (fun x => φ.val (t, x)) ∂timeVol T = 0

def NonparabolicSolution (T : ℝ) (b : ℝ → Velocity) (u : ℝ → Scalar) : Prop :=
  LinftyTimeL2 T u ∧ DistributionalSolution T b u ∧ ¬ L2TimeH1 T u

def AutonomousStatement : Prop :=
  ∃ b : Velocity, L2Velocity b ∧ DivergenceFree b ∧
    ∀ T : ℝ, 0 < T → L2TimeVelocity T (fun _ => b) ∧
      ∃ u : ℝ → Scalar, NonparabolicSolution T (fun _ => b) u

def OriginalStatement : Prop :=
  ∀ T : ℝ, 0 < T →
    (∃ b : ℝ → Velocity, L2TimeVelocity T b ∧ (∀ᵐ t ∂timeVol T, DivergenceFree (b t)) ∧
      ∃ u : ℝ → Scalar, NonparabolicSolution T b u) ∧
    (∃ b : Velocity, L2Velocity b ∧ DivergenceFree b ∧
      ∃ u : ℝ → Scalar, NonparabolicSolution T (fun _ => b) u)

theorem original_of_autonomous (h : AutonomousStatement) : OriginalStatement := by
  obtain ⟨b, hb, hdiv, hall⟩ := h
  intro T hT
  obtain ⟨hbT, hu⟩ := hall T hT
  exact ⟨⟨fun _ => b, hbT, Filter.Eventually.of_forall (fun _ => hdiv), hu⟩,
    ⟨b, hb, hdiv, hu⟩⟩

end HYM092
