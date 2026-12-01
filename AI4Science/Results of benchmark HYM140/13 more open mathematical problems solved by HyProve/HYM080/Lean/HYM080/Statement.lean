import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Statement of HYM080 in transverse dimension `n = N - 1`. Time is real;
all assertions about a solution refer to positive time. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

abbrev Transverse (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Field (n : ℕ) := ℝ → Transverse n → ℝ → ℝ

/-- Independent standard Gaussian displacements in the transverse and vertical directions. -/
def standardNoise (n : ℕ) : Measure (Transverse n × ℝ) :=
  (ProbabilityTheory.stdGaussian (Transverse n)).prod (ProbabilityTheory.gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (standardNoise n) := by
  unfold standardNoise
  infer_instance

/-- Heat evolution with generator Δ: the noise in each coordinate has variance 2t. -/
def heat {n : ℕ} (t : ℝ) (v : Transverse n → ℝ → ℝ) (p : Transverse n) (z : ℝ) : ℝ :=
  ∫ y, v (p + Real.sqrt (2 * t) • y.1) (z + Real.sqrt (2 * t) * y.2) ∂standardNoise n

def subgraph {n : ℕ} (γ : Transverse n → ℝ) (p : Transverse n) (z : ℝ) : ℝ :=
  if z ≤ γ p then 1 else 0

structure Reaction (f : ℝ → ℝ) : Prop where
  regular : ContDiffOn ℝ 1 f (Icc 0 1)
  at_zero : f 0 = 0
  at_one : f 1 = 0

structure GraphData {n : ℕ} (γ : Transverse n → ℝ) : Prop where
  measurable : AEMeasurable γ volume
  locallyBounded : ∀ R : ℝ, 0 < R → ∃ C : ℝ,
    ∀ᵐ p ∂(volume.restrict (Metric.closedBall (0 : Transverse n) R)), |γ p| ≤ C
  exterior : ∃ g : Transverse n → ℝ, γ =ᵐ[volume] g ∧
    (∃ R : ℝ, 0 < R ∧ ContDiffOn ℝ 1 g {p | R < ‖p‖}) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Transverse n, R < ‖p‖ → ‖fderiv ℝ g p‖ < ε

/-- Positive-time pointwise representative of the bounded mild solution.
The integral equation incorporates the discontinuous initial datum. -/
structure IsMildSolution {n : ℕ} (f : ℝ → ℝ) (γ : Transverse n → ℝ)
    (u : Field n) : Prop where
  measurable : Measurable (fun y : ℝ × (Transverse n × ℝ) =>
    if 0 < y.1 then u y.1 y.2.1 y.2.2 else 0)
  range : ∀ t : ℝ, 0 < t → ∀ p z, u t p z ∈ Icc 0 1
  duhamel : ∀ t : ℝ, 0 < t → ∀ p z,
    u t p z = heat t (subgraph γ) p z +
      ∫ s in Ioo 0 t, heat (t - s) (fun q w => f (u s q w)) p z

/-- A total inverse-height function. The assertion `RegularLevels` proves existence
and uniqueness at every level where the inverse is used. -/
def levelHeight {n : ℕ} (u : Field n) (t : ℝ) (p : Transverse n) (l : ℝ) : ℝ :=
  Classical.epsilon fun z => u t p z = l

theorem levelHeight_spec {n : ℕ} {u : Field n} {t l : ℝ} {p : Transverse n}
    (h : ∃ z, u t p z = l) : u t p (levelHeight u t p l) = l :=
  Classical.epsilon_spec h

def RegularLevels {n : ℕ} (u : Field n) : Prop :=
  (∀ t : ℝ, 0 < t → ∀ p : Transverse n, ∀ l ∈ Ioo (0 : ℝ) 1, ∃! z, u t p z = l) ∧
  (∀ t : ℝ, 0 < t → ∀ l ∈ Ioo (0 : ℝ) 1, Differentiable ℝ (fun p => levelHeight u t p l)) ∧
  (∀ t : ℝ, 0 < t → ∀ z : ℝ, Differentiable ℝ (fun p => u t p z))

/-- Uniform-in-space and uniform-in-level convergence of the gradient to zero.
The threshold time is chosen before the transverse point and the level. -/
def LevelDecay {n : ℕ} (u : Field n) (levels : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
    ∀ p : Transverse n, ∀ l ∈ levels, ‖fderiv ℝ (fun q => levelHeight u t q l) p‖ < ε

def TransverseDecay {n : ℕ} (u : Field n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
    ∀ (p : Transverse n) (z : ℝ), ‖fderiv ℝ (fun q => u t q z) p‖ < ε

def PositiveSpeedFront (f : ℝ → ℝ) : Prop :=
  ∃ (c : ℝ) (φ : ℝ → ℝ), 0 < c ∧ ContDiff ℝ 2 φ ∧
    (∀ z, deriv (deriv φ) z + c * deriv φ z + f (φ z) = 0) ∧
    (∀ z, φ z ∈ Ioo (0 : ℝ) 1) ∧
    Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0)

def WellPosed {n : ℕ} (f : ℝ → ℝ) (γ : Transverse n → ℝ) : Prop :=
  (∃ u : Field n, IsMildSolution f γ u) ∧
    ∀ u v : Field n, IsMildSolution f γ u → IsMildSolution f γ v →
      ∀ t : ℝ, 0 < t → ∀ p z, u t p z = v t p z

/-- The strengthened assertion on page 19 of HYM080.pdf. -/
def Remark41Statement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (f : ℝ → ℝ) (γ : Transverse n → ℝ),
    Reaction f → GraphData γ →
    WellPosed f γ ∧ ∀ u : Field n, IsMildSolution f γ u →
      RegularLevels u ∧ LevelDecay u (Ioo 0 1) ∧ TransverseDecay u

/-- Theorem 1.1 / the benchmark problem. -/
def OriginalStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (f : ℝ → ℝ) (γ : Transverse n → ℝ),
    Reaction f → GraphData γ → PositiveSpeedFront f →
    WellPosed f γ ∧ ∀ u : Field n, IsMildSolution f γ u →
      RegularLevels u ∧ (∀ l₀ ∈ Ioo (0 : ℝ) 1, LevelDecay u (Ioc 0 l₀)) ∧ TransverseDecay u

theorem levelDecay_mono {n : ℕ} {u : Field n} {s r : Set ℝ}
    (hsr : s ⊆ r) (h : LevelDecay u r) : LevelDecay u s := by
  intro ε hε
  filter_upwards [h ε hε] with t ht p l hl
  exact ht p l (hsr hl)

/-- The logical reduction from the original problem to Remark 4.1. -/
theorem original_of_remark41 (h : Remark41Statement) : OriginalStatement := by
  intro n hn f γ hf hγ _
  obtain ⟨hwp, hsol⟩ := h n hn f γ hf hγ
  refine ⟨hwp, ?_⟩
  intro u hu
  obtain ⟨hreg, hlev, hgrad⟩ := hsol u hu
  refine ⟨hreg, ?_, hgrad⟩
  intro l₀ hl₀
  apply levelDecay_mono (s := Ioc 0 l₀) (r := Ioo 0 1) ?_ hlev
  intro l hl
  exact ⟨hl.1, hl.2.trans_lt hl₀.2⟩

end HYM080
