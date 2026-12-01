module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic

/-! Integration by parts on a bounded logarithmic annulus, and its
limit when the inner circle shrinks. Only pure coordinate derivatives
of the Green fluxes are used here. -/

public section
open MeasureTheory Real Filter Set
open scoped Topology Interval

namespace HYM092.DiscEquation

private theorem continuousOn_left_slice {a b c d y : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (uIcc a b ×ˢ uIcc c d)) (hy : y ∈ uIcc c d) :
    ContinuousOn (fun x => f x y) (uIcc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)

private theorem continuousOn_right_slice {a b c d x : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (uIcc a b ×ˢ uIcc c d)) (hx : x ∈ uIcc a b) :
    ContinuousOn (fun y => f x y) (uIcc c d) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)

theorem rectangle_green {A B : ℝ} {F G Ft Ga : ℝ → ℝ → ℝ}
    (hcF : ContinuousOn F.uncurry (uIcc A B ×ˢ uIcc (-π) π))
    (hcFt : ContinuousOn Ft.uncurry (uIcc A B ×ˢ uIcc (-π) π))
    (hcGa : ContinuousOn Ga.uncurry (uIcc A B ×ˢ uIcc (-π) π))
    (hF : ∀ t ∈ uIcc A B, ∀ θ ∈ uIcc (-π) π, HasDerivAt (fun u => F u θ) (Ft t θ) t)
    (hG : ∀ t ∈ uIcc A B, ∀ θ ∈ uIcc (-π) π, HasDerivAt (G t) (Ga t θ) θ)
    (hangle : ∀ t ∈ uIcc A B, G t π = G t (-π)) :
    (∫ t in A..B, ∫ θ in -π..π, Ft t θ + Ga t θ) =
      (∫ θ in -π..π, F B θ) - (∫ θ in -π..π, F A θ) := by
  have hfst : IntegrableOn Ft.uncurry (uIoc A B ×ˢ uIoc (-π) π) :=
    (hcFt.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  calc
    _ = ∫ t in A..B, ∫ θ in -π..π, Ft t θ := by
      apply intervalIntegral.integral_congr
      intro t ht
      change (∫ θ in -π..π, Ft t θ + Ga t θ) = ∫ θ in -π..π, Ft t θ
      rw [intervalIntegral.integral_add (continuousOn_right_slice hcFt ht).intervalIntegrable
        (continuousOn_right_slice hcGa ht).intervalIntegrable,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (hG t ht)
          (continuousOn_right_slice hcGa ht).intervalIntegrable, hangle t ht, sub_self, add_zero]
    _ = ∫ θ in -π..π, ∫ t in A..B, Ft t θ := intervalIntegral_intervalIntegral_swap hfst
    _ = ∫ θ in -π..π, F B θ - F A θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t ht θ hθ)
        (continuousOn_left_slice hcFt hθ).intervalIntegrable
    _ = _ := intervalIntegral.integral_sub
      (continuousOn_right_slice hcF right_mem_uIcc).intervalIntegrable
      (continuousOn_right_slice hcF left_mem_uIcc).intervalIntegrable

theorem halfline_green {A : ℝ} {f boundary : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi A)) (hboundary : Tendsto boundary atTop (𝓝 0))
    (houter : boundary A = 0)
    (hannulus : ∀ B ≥ A, (∫ t in A..B, f t) = boundary B - boundary A) :
    (∫ t in Ioi A, f t) = 0 := by
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi A hf tendsto_id)
  apply hboundary.congr'
  filter_upwards [eventually_ge_atTop A] with t ht
  simpa [houter] using (hannulus t ht).symm

end HYM092.DiscEquation
