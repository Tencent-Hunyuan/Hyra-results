module

public import HYM092.Statement
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.NormNum

/-! # Representatives on the fundamental square

The quotient projection restricts to a bijection on the half-open cell.
The closed square used for integration differs from it only on a null set.
All transfer statements below therefore hold with respect to the measure in
the original weak PDE, including for arbitrary representatives of L² classes. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace HYM092

def halfOpenCell : Set Plane :=
  Ico (-(1 : ℝ) / 2) (1 / 2) ×ˢ Ico (-(1 : ℝ) / 2) (1 / 2)

/-- Principal representatives in [-1/2,1/2), in each component. -/
def representative (x : Torus) : Plane :=
  (((AddCircle.equivIco (1 : ℝ) (-(1 : ℝ) / 2)) x.1).val,
   ((AddCircle.equivIco (1 : ℝ) (-(1 : ℝ) / 2)) x.2).val)

def extendCell {F : Type*} (f : Plane → F) : Torus → F := f ∘ representative

theorem representative_mem (x : Torus) : representative x ∈ halfOpenCell := by
  have hend : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  exact ⟨hend ▸ (AddCircle.equivIco (1 : ℝ) (-(1 : ℝ) / 2) x.1).property,
    hend ▸ (AddCircle.equivIco (1 : ℝ) (-(1 : ℝ) / 2) x.2).property⟩

@[simp] theorem project_representative (x : Torus) : project (representative x) = x := by
  ext <;> simp [project, representative]

theorem representative_project_of_mem {x : Plane} (hx : x ∈ halfOpenCell) :
    representative (project x) = x := by
  have hend : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  apply Prod.ext
  · exact AddCircle.equivIco_coe_of_mem (hend.symm ▸ hx.1)
  · exact AddCircle.equivIco_coe_of_mem (hend.symm ▸ hx.2)

@[simp] theorem extendCell_lift {F : Type*} (f : Torus → F) : extendCell (lift f) = f := by
  funext x
  simp [extendCell, lift]

theorem cellVol_eq_prod :
    cellVol = (volume.restrict (Icc (-(1 : ℝ) / 2) (1 / 2))).prod
      (volume.restrict (Icc (-(1 : ℝ) / 2) (1 / 2))) :=
  (Measure.prod_restrict (μ := volume) (ν := volume) _ _).symm

theorem cellVol_eq_halfOpen :
    cellVol = (volume : Measure Plane).restrict halfOpenCell := by
  rw [cellVol_eq_prod, ← restrict_Ico_eq_restrict_Icc, Measure.prod_restrict]
  rfl

theorem ae_mem_halfOpenCell : ∀ᵐ x ∂cellVol, x ∈ halfOpenCell := by
  rw [cellVol_eq_halfOpen]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

theorem lift_extendCell_ae {F : Type*} (f : Plane → F) :
    lift (extendCell f) =ᵐ[cellVol] f :=
  ae_mem_halfOpenCell.mono (fun _ hx => congrArg f (representative_project_of_mem hx))

theorem representative_measurable : Measurable representative := by
  have h : Measurable (fun x : UnitAddCircle =>
      ((AddCircle.equivIco (1 : ℝ) (-(1 : ℝ) / 2)) x).val) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 : ℝ) / 2)).measurable
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

/-- The measure chosen in the weak formulation pushes forward to the
usual product of the two unit-circle Lebesgue (probability Haar) measures. -/
theorem project_measurePreserving :
    MeasurePreserving project cellVol (volume : Measure Torus) := by
  rw [cellVol_eq_prod, ← restrict_Ioc_eq_restrict_Icc]
  have h := UnitAddCircle.measurePreserving_mk (-(1 : ℝ) / 2)
  have hend : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  rw [hend] at h
  exact h.prod h

theorem representative_measurePreserving :
    MeasurePreserving representative (volume : Measure Torus) cellVol := by
  refine ⟨representative_measurable, ?_⟩
  rw [← project_measurePreserving.map_eq,
    Measure.map_map representative_measurable project_measurePreserving.measurable]
  have h : representative ∘ project =ᵐ[cellVol] id :=
    ae_mem_halfOpenCell.mono (fun _ hx => representative_project_of_mem hx)
  rw [Measure.map_congr h, Measure.map_id]

theorem memLp_lift_iff (f : Torus → ℝ) (p : ℝ≥0∞) :
    MemLp (lift f) p cellVol ↔ MemLp f p (volume : Measure Torus) := by
  constructor
  · intro h
    have h' : MemLp (extendCell (lift f)) p (volume : Measure Torus) :=
      h.comp_measurePreserving representative_measurePreserving
    simpa using h'
  · exact fun h => h.comp_measurePreserving project_measurePreserving

theorem L2Scalar_extendCell_iff (f : Plane → ℝ) :
    L2Scalar (extendCell f) ↔ MemLp f 2 cellVol :=
  memLp_congr_ae (lift_extendCell_ae f)

theorem L2Velocity_extendCell_iff (b : Plane → Plane) :
    L2Velocity (extendCell b) ↔
      MemLp (fun x => (b x).1) 2 cellVol ∧ MemLp (fun x => (b x).2) 2 cellVol :=
  and_congr (memLp_congr_ae ((lift_extendCell_ae b).mono (fun _ h => congrArg Prod.fst h)))
    (memLp_congr_ae ((lift_extendCell_ae b).mono (fun _ h => congrArg Prod.snd h)))

theorem pairing_extendCell (f φ : Plane → ℝ) :
    pairing (extendCell f) φ = ∫ x, f x * φ x ∂cellVol :=
  integral_congr_ae ((lift_extendCell_ae f).mono (fun x h => congrArg (· * φ x) h))

theorem weakOperator_extendCell (b : Plane → Plane) (u φ : Plane → ℝ) :
    weakOperator (extendCell b) (extendCell u) φ =
      (∫ x, u x * lap φ x ∂cellVol) +
      (∫ x, u x * (b x).1 * dx φ x ∂cellVol) +
      (∫ x, u x * (b x).2 * dy φ x ∂cellVol) := by
  change pairing (extendCell u) (lap φ) +
    pairing (extendCell (fun x => u x * (b x).1)) (dx φ) +
    pairing (extendCell (fun x => u x * (b x).2)) (dy φ) = _
  rw [pairing_extendCell, pairing_extendCell, pairing_extendCell]

theorem divergenceFree_extendCell_iff (b : Plane → Plane) :
    DivergenceFree (extendCell b) ↔ ∀ φ : SpaceTest,
      (∫ x, (b x).1 * dx φ.val x ∂cellVol) +
      (∫ x, (b x).2 * dy φ.val x ∂cellVol) = 0 := by
  change (∀ φ : SpaceTest,
    pairing (extendCell (fun x => (b x).1)) (dx φ.val) +
    pairing (extendCell (fun x => (b x).2)) (dy φ.val) = 0) ↔ _
  simp only [pairing_extendCell]

theorem weakGradient_extendCell_iff (u : Plane → ℝ) (g : Plane → Plane) :
    WeakGradient (extendCell u) (extendCell g) ↔ ∀ φ : SpaceTest,
      (∫ x, u x * dx φ.val x ∂cellVol) = -(∫ x, (g x).1 * φ.val x ∂cellVol) ∧
      (∫ x, u x * dy φ.val x ∂cellVol) = -(∫ x, (g x).2 * φ.val x ∂cellVol) := by
  change (∀ φ : SpaceTest,
    pairing (extendCell u) (dx φ.val) =
      -pairing (extendCell (fun x => (g x).1)) φ.val ∧
    pairing (extendCell u) (dy φ.val) =
      -pairing (extendCell (fun x => (g x).2)) φ.val) ↔ _
  simp only [pairing_extendCell]

end HYM092
