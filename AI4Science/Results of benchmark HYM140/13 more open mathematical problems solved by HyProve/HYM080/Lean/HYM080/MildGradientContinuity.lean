import HYM080.HeatGradientContinuity
import HYM080.VolterraContinuity
import HYM080.MildFirstDerivative
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Joint continuity of a bounded measurable-source Duhamel field and its
first spatial derivative. This also applies to the linearized components. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

variable {n : ℕ}

private theorem shiftedParam_continuousAt (k : ℝ) (w : ℝ × HeatPoint n) :
    ContinuousAt (fun y : ℝ × HeatPoint n => (y.1-k, y.2)) w :=
  (continuous_fst.sub continuous_const).continuousAt.prodMk continuous_snd.continuousAt

/-- The space derivative is continuous jointly in positive evolution time
and in every space coordinate, for bounded measurable initial and source fields. -/
theorem mildSpatialDerivative_continuousAt {a t Bv BG : ℝ}
    {v : Transverse n → ℝ → ℝ} {G : Field n}
    (hat : a < t) (hv : Measurable (Function.uncurry v))
    (hG : Measurable (fun y : ℝ × HeatPoint n => G y.1 y.2.1 y.2.2))
    (hvB : ∀ q z, ‖v q z‖ ≤ Bv) (hGB : ∀ s q z, ‖G s q z‖ ≤ BG) (x : HeatPoint n) :
    ContinuousAt (fun w : ℝ × HeatPoint n => mildSpatialDerivative a w.1 v G w.2) (t,x) := by
  have hC : 0 ≤ heatGradientConstant n * BG :=
    mul_nonneg (heatGradientConstant_nonneg n) ((norm_nonneg _).trans (hGB a 0 0))
  apply ContinuousAt.add
  · exact (spatialHeatDerivative_continuousAt_pos hv hvB
      (w₀ := (t-a,x)) (sub_pos.mpr hat)).comp
        (f := fun w : ℝ × HeatPoint n => (w.1-a,w.2)) (shiftedParam_continuousAt a (t,x))
  · apply volterra_continuousAt_of_sqrt_bound (b := t+1) (C := heatGradientConstant n * BG)
      (J := fun s r y => spatialHeatDerivative (r-s) (G s) y) ⟨hat, by linarith⟩ hC x
    · intro r _ y
      exact (measurable_spatialHeatDerivative_param (measurable_const.sub measurable_id)
        (p := fun _ : ℝ => y.1) (z := fun _ : ℝ => y.2) measurable_const measurable_const hG).aestronglyMeasurable
    · intro r _ s hs y
      exact spatialHeatDerivative_norm_le (sub_pos.mpr hs.2) (hGB s) y
    · intro s hs
      have hsM : Measurable (Function.uncurry (G s)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      exact (spatialHeatDerivative_continuousAt_pos hsM (hGB s)
        (w₀ := (t-s,x)) (sub_pos.mpr hs.2)).comp
          (f := fun w : ℝ × HeatPoint n => (w.1-s,w.2)) (shiftedParam_continuousAt s (t,x))

theorem mildSpatialDuhamel_continuousAt {a t Bv BG : ℝ}
    {v : Transverse n → ℝ → ℝ} {G : Field n}
    (hat : a < t) (hv : AEMeasurable (Function.uncurry v) volume)
    (hG : Measurable (fun y : ℝ × HeatPoint n => G y.1 y.2.1 y.2.2))
    (hvB : ∀ q z, ‖v q z‖ ≤ Bv) (hGB : ∀ s q z, ‖G s q z‖ ≤ BG) (x : HeatPoint n) :
    ContinuousAt (fun w : ℝ × HeatPoint n => mildSpatialDuhamel a w.1 v G w.2) (t,x) := by
  let b := t + 1
  have htb : t < b := by dsimp [b]; linarith
  have hBG : 0 ≤ BG := (norm_nonneg _).trans (hGB a 0 0)
  have hpin : 0 < b-a := sub_pos.mpr (hat.trans htb)
  have hC : 0 ≤ BG * Real.sqrt (b-a) := mul_nonneg hBG (Real.sqrt_nonneg _)
  apply ContinuousAt.add
  · exact (heat_continuousAt_pos hv hvB
      (w₀ := (t-a,x)) (sub_pos.mpr hat)).comp
        (f := fun w : ℝ × HeatPoint n => (w.1-a,w.2)) (shiftedParam_continuousAt a (t,x))
  · apply volterra_continuousAt_of_sqrt_bound (b := b) (C := BG * Real.sqrt (b-a))
      (J := fun s r y => heat (r-s) (G s) y.1 y.2) ⟨hat,htb⟩ hC x
    · intro r _ y
      exact (measurable_heat_param (measurable_const.sub measurable_id)
        (p := fun _ : ℝ => y.1) (z := fun _ : ℝ => y.2) measurable_const measurable_const hG).aestronglyMeasurable
    · intro r hr s hs y
      apply (heat_norm_le (hGB s) (r-s) y.1 y.2).trans
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr hs.2))).mpr
      apply mul_le_mul_of_nonneg_left _ hBG
      exact Real.sqrt_le_sqrt (by linarith [hr.2, hs.1])
    · intro s hs
      have hsM : Measurable (Function.uncurry (G s)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      exact (heat_continuousAt_pos hsM.aemeasurable (hGB s)
        (w₀ := (t-s,x)) (sub_pos.mpr hs.2)).comp
          (f := fun w : ℝ × HeatPoint n => (w.1-s,w.2)) (shiftedParam_continuousAt s (t,x))

end HYM080
