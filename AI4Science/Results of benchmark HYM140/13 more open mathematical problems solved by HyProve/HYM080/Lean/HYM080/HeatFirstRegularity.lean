import HYM080.HeatFirstDerivative
import HYM080.HeatGradientContinuity

/-! Positive-time spatial C¹ regularity of heat convolution with bounded Borel
data. The computed derivative also depends measurably on varying bounded data. -/

noncomputable section
open Filter Set
open scoped Topology
namespace HYM080

theorem spatialHeat_contDiff_one {n : ℕ} {t B : ℝ} {v : Transverse n → ℝ → ℝ}
    (ht : 0 < t) (hv : Measurable (Function.uncurry v)) (hB : ∀ p z, ‖v p z‖ ≤ B) :
    ContDiff ℝ 1 (fun x : HeatPoint n => heat t v x.1 x.2) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨spatialHeatDerivative t v, continuous_iff_continuousAt.mpr ?_, spatialHeat_hasFDerivAt ht hv hB⟩
  intro x
  exact (spatialHeatDerivative_continuousAt_pos hv hB (w₀ := (t,x)) ht).comp
    (continuous_const.prodMk continuous_id).continuousAt

theorem fderiv_spatialHeat_continuousOn_pos {n : ℕ} {v : Transverse n → ℝ → ℝ} {B : ℝ}
    (hv : Measurable (Function.uncurry v)) (hB : ∀ p z, ‖v p z‖ ≤ B) :
    ContinuousOn (fun w : ℝ × HeatPoint n =>
      fderiv ℝ (fun a : HeatPoint n => heat w.1 v a.1 a.2) w.2) {w | 0 < w.1} := by
  apply (spatialHeatDerivative_continuousOn_pos hv hB).congr
  intro w hw
  exact fderiv_spatialHeat hw hv hB w.2

theorem measurable_fderiv_spatialHeat_param {n : ℕ} {α : Type*} [MeasurableSpace α]
    {τ : α → ℝ} {p : α → Transverse n} {z : α → ℝ} {v : α → Transverse n → ℝ → ℝ}
    (hτ : Measurable τ) (hp : Measurable p) (hz : Measurable z)
    (hv : Measurable (fun y : α × HeatPoint n => v y.1 y.2.1 y.2.2))
    (hpos : ∀ a, 0 < τ a) (hb : ∀ a, ∃ B : ℝ, ∀ q w, ‖v a q w‖ ≤ B) :
    Measurable (fun a => fderiv ℝ (fun x : HeatPoint n => heat (τ a) (v a) x.1 x.2) (p a,z a)) := by
  have heq : (fun a => fderiv ℝ (fun x : HeatPoint n => heat (τ a) (v a) x.1 x.2) (p a,z a)) =
      (fun a => spatialHeatDerivative (τ a) (v a) (p a,z a)) := by
    funext a
    obtain ⟨B,hB⟩ := hb a
    have hva : Measurable (Function.uncurry (v a)) :=
      hv.comp ((measurable_const (a := a)).prodMk (measurable_id : Measurable (@id (HeatPoint n))))
    exact fderiv_spatialHeat (hpos a) hva hB (p a,z a)
  rw [heq]
  exact measurable_spatialHeatDerivative_param hτ hp hz hv

end HYM080
