module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import HYM034.Foundation.Spec

@[expose] public section

/-! The weighted chord function and two-source nonuniqueness in Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped Real

namespace HYM034

def chord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (K : Set E) (p u : E) : ℝ :=
  α * ∫ t : ℝ, K.indicator (fun _ => (1 : ℝ)) (p + t • u) * |t| ^ (α - 1)

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Two-source nonuniqueness on the Euclidean unit sphere with its surface measure. -/
def HyProverTarget : Prop :=
  ∀ α : ℝ, 0 < α →
    ∀ n : ℕ, 2 ≤ n →
      ∀ p₁ p₂ : Space n, p₁ ≠ p₂ →
        ∃ K L : Set (Space n),
          (IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty) ∧
          (IsCompact L ∧ Convex ℝ L ∧ (interior L).Nonempty) ∧
          K ≠ L ∧
          ∀ p ∈ ({p₁, p₂} : Set (Space n)),
            ∀ᵐ (u : Metric.sphere (0 : Space n) 1) ∂(volume : Measure (Space n)).toSphere,
              chord α K p u.1 = chord α L p u.1

/-- Benchmark uniqueness with the dimension and positive order universally quantified. -/
def UniversalDetermination : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n : ℕ, 2 ≤ n → ∀ (K L : Set (Space n)) (p₁ p₂ : Space n),
    (IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty) →
    (IsCompact L ∧ Convex ℝ L ∧ (interior L).Nonempty) → p₁ ≠ p₂ →
    (∀ p ∈ ({p₁, p₂} : Set (Space n)),
      ∀ᵐ (u : Metric.sphere (0 : Space n) 1) ∂(volume : Measure (Space n)).toSphere,
        chord α K p u.1 = chord α L p u.1) → K = L

theorem positive_interval_mass (α a b : ℝ) (hα : 0 < α) :
    α * (∫ t in a..b, t ^ (α - 1)) = b ^ α - a ^ α := by
  rw [integral_rpow (Or.inl (by linarith : -1 < α - 1))]
  rw [sub_add_cancel]
  field_simp

def twist (α : ℝ) : ℝ := 3 * (α + 1) * (17 * α + 37) / 140

theorem twist_pos {α : ℝ} (hα : 0 < α) : 0 < twist α := by
  unfold twist
  positivity

theorem twist_one : twist 1 = 81 / 35 := by norm_num [twist]

private theorem rayIntegrable {K : Set HYM034.Foundation.Plane} (hK : IsCompact K)
    (p u : HYM034.Foundation.Plane) (hu : u ≠ 0) :
    Integrable (fun t : ℝ => K.indicator (fun _ => (1 : ℝ)) (p + t • u)) := by
  let line : ℝ → HYM034.Foundation.Plane := fun t => p + t • u
  have he : Topology.IsClosedEmbedding line :=
    (Homeomorph.addLeft p).isClosedEmbedding.comp (isClosedEmbedding_smul_left (𝕜 := ℝ) hu)
  have hc : IsCompact (line ⁻¹' K) := he.isProperMap.isCompact_preimage hK
  have h : Integrable ((line ⁻¹' K).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hc.isClosed.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  exact h

theorem chord_one_eq_rays {K : Set HYM034.Foundation.Plane} (hK : IsCompact K)
    (p u : HYM034.Foundation.Plane) (hu : HYM034.Foundation.IsUnitDirection u) :
    chord 1 K p u = HYM034.Foundation.directedXRay K p u + HYM034.Foundation.directedXRay K p (-u) := by
  have hne : u ≠ 0 := by
    rintro rfl
    norm_num [HYM034.Foundation.IsUnitDirection] at hu
  let f : ℝ → ℝ := fun t => K.indicator (fun _ => (1 : ℝ)) (p + t • u)
  have hint : Integrable f := rayIntegrable hK p u hne
  have hsplit := integral_add_compl (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hneg : (∫ t in Ici (0 : ℝ), f (-t)) = ∫ t in Iic (0 : ℝ), f t := by
    rw [integral_Ici_eq_integral_Ioi, integral_comp_neg_Ioi, neg_zero]
  simp only [chord, sub_self, Real.rpow_zero, mul_one, one_mul]
  change (∫ t, f t) = _ + _
  unfold HYM034.Foundation.directedXRay
  have hr : (∫ t in Ici (0 : ℝ), K.indicator (fun _ => (1 : ℝ)) (p + t • (-u))) =
      ∫ t in Iic (0 : ℝ), f t := by simpa [f, neg_smul, smul_neg] using hneg
  rw [hr, integral_Ici_eq_integral_Ioi]
  simpa [f] using hsplit.symm

def SameChordAE (α : ℝ) (K L : Set HYM034.Foundation.Plane) (p : HYM034.Foundation.Plane) : Prop :=
  ∀ᵐ θ ∂(volume.restrict (Ico (0 : ℝ) (2 * Real.pi))),
    chord α K p (HYM034.Foundation.angleDirection θ) = chord α L p (HYM034.Foundation.angleDirection θ)

/-- Lift a planar set lying above the source axis by attaching the ball of radius y
in the extra coordinates. Along a source line this is a direction-only gate. -/
def coneLift {F : Type*} [Norm F] (A : Set HYM034.Foundation.Plane) : Set (HYM034.Foundation.Plane × F) :=
  {z | z.1 ∈ A ∧ ‖z.2‖ ≤ z.1.2}

theorem chord_cone_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α a : ℝ) (A : Set HYM034.Foundation.Plane) (above : ∀ v ∈ A, 0 < v.2)
    (u : HYM034.Foundation.Plane) (w : F) :
    chord α (coneLift A) (((a,0) : HYM034.Foundation.Plane),(0 : F)) (u,w) =
      if ‖w‖ ≤ |u.2| then chord α A (a,0) u else 0 := by
  classical
  let p : HYM034.Foundation.Plane := (a,0)
  have hmem (t : ℝ) :
      ((p, (0 : F)) + t • (u,w)) ∈ coneLift A ↔ (p + t • u ∈ A ∧ ‖w‖ ≤ |u.2|) := by
    change (p + t • u ∈ A ∧ ‖0 + t • w‖ ≤ 0 + t * u.2) ↔ _
    by_cases ha : p + t • u ∈ A
    · have hy : 0 < t * u.2 := by simpa [p] using above _ ha
      have ht : 0 < |t| := abs_pos.mpr (left_ne_zero_of_mul hy.ne')
      simp only [ha, true_and, zero_add, norm_smul, Real.norm_eq_abs]
      calc
        |t| * ‖w‖ ≤ t * u.2 ↔ |t| * ‖w‖ ≤ |t| * |u.2| := by rw [← abs_mul, abs_of_pos hy]
        _ ↔ ‖w‖ ≤ |u.2| := by exact mul_le_mul_iff_right₀ ht
    · simp [ha]
  by_cases hw : ‖w‖ ≤ |u.2|
  · rw [ite_eq_left hw]
    unfold chord
    apply congrArg (α * ·)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    have e := hmem t
    change (coneLift A).indicator (fun _ => (1 : ℝ)) ((p,0) + t • (u,w)) * _ =
      A.indicator (fun _ => (1 : ℝ)) (p + t • u) * _
    by_cases h : p + t • u ∈ A
    · rw [Set.indicator_of_mem (e.mpr ⟨h,hw⟩), Set.indicator_of_mem h]
    · have hn : (p, (0 : F)) + t • (u,w) ∉ coneLift A := fun z => h (e.mp z).1
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem h]
  · rw [ite_eq_right hw]
    unfold chord
    have hz (t : ℝ) : (p, (0 : F)) + t • (u,w) ∉ coneLift A :=
      fun z => hw ((hmem t).mp z).2
    have hzero (t : ℝ) :
        (coneLift A).indicator (fun _ => (1 : ℝ)) ((p, (0 : F)) + t • (u,w)) = 0 :=
      Set.indicator_of_notMem (hz t) _
    change α * (∫ t : ℝ, (coneLift A).indicator (fun _ => (1 : ℝ)) ((p,0) + t • (u,w)) *
      |t| ^ (α - 1)) = 0
    simp only [hzero, zero_mul, integral_zero, mul_zero]

/-- On any line meeting a body in a positive interval, the weight measures the
difference of the powers of its endpoints, including a degenerate interval. -/
theorem chord_on_positive_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (K : Set E) (p u : E) (hsec : ∀ t : ℝ, p + t • u ∈ K ↔ t ∈ Icc a b) :
    chord α K p u = b ^ α - a ^ α := by
  classical
  have heq : (fun t : ℝ => K.indicator (fun _ => (1 : ℝ)) (p + t • u) * |t| ^ (α - 1))
      = (Icc a b).indicator (fun t : ℝ => t ^ (α - 1)) := by
    funext t
    by_cases ht : t ∈ Icc a b
    · simp [Set.indicator_of_mem ht, Set.indicator_of_mem ((hsec t).mpr ht), abs_of_nonneg (ha.trans ht.1)]
    · simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt (hsec t).mp ht)]
  unfold chord
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  exact positive_interval_mass α a b hα

end HYM034
