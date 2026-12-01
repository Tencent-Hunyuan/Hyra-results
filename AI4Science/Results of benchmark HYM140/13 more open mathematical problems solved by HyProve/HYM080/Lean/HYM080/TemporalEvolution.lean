import HYM080.Classical
import HYM080.Comparison
import HYM080.TimeDiagonal
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A positive-time mild solution satisfies the classical evolution once
its spatial smoothing and the short-time Gaussian generator are available. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

private abbrev positiveStrip (n : ℕ) : Set (ℝ × PhysicalSpace n) :=
  Ioi (0 : ℝ) ×ˢ univ

/-- The Gaussian generator and the diagonal source term identify the right
derivative. Continuity of the Laplacian upgrades it to a two-sided derivative. -/
theorem IsMildSolution.classical_of_spatial_estimates {n : ℕ} {f : ℝ → ℝ}
    {γ : Transverse n → ℝ} {u : Field n} (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume)
    (hcont : ContinuousOn (Function.uncurry (spatialValue u)) (positiveStrip n))
    (hspace : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (spatialValue u t))
    (hD : ContinuousOn (fun w : ℝ × PhysicalSpace n =>
      fderiv ℝ (spatialValue u w.1) w.2) (positiveStrip n))
    (hDD : ContinuousOn (fun w : ℝ × PhysicalSpace n =>
      fderiv ℝ (fderiv ℝ (spatialValue u w.1)) w.2) (positiveStrip n))
    (hgenerator : ∀ t : ℝ, 0 < t → ∀ x : PhysicalSpace n,
      Tendsto (fun h : ℝ => (heat h (u t) x.1 x.2 - spatialValue u t x) / h)
        (𝓝[>] 0) (𝓝 (coordinateLaplacian (spatialValue u t) x))) :
    ClassicalEvolution f u := by
  let G (s : ℝ) (q : Transverse n) (w : ℝ) := f (if 0 < s then u s q w else 0)
  have hGmeas : Measurable (fun y : ℝ × PhysicalSpace n => G y.1 y.2.1 y.2.2) :=
    hu.measurable_reaction hf
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith
  have hGb (s : ℝ) (q : Transverse n) (w : ℝ) : ‖G s q w‖ ≤ (K : ℝ) := by
    let v := if 0 < s then u s q w else 0
    have hval : v ∈ Icc (0:ℝ) 1 := by
      dsimp [v]
      split_ifs with hs
      · exact hu.range s hs q w
      · simp
    have hd := hK.dist_le_mul v hval 0 (by simp)
    rw [hf.at_zero, dist_zero_right, dist_zero_right] at hd
    have hvle : ‖v‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hval.1] using hval.2
    exact hd.trans (by simpa using mul_le_mul_of_nonneg_left hvle K.2)
  have hreact : ContinuousOn (fun y : ℝ × PhysicalSpace n => f (spatialValue u y.1 y.2))
      (positiveStrip n) :=
    hf.regular.continuousOn.comp hcont (fun y hy => hu.range y.1 hy.1 y.2.1 y.2.2)
  have rhsCont : ContinuousOn (Function.uncurry (rhs f u)) (positiveStrip n) := by
    have hcL : ContinuousOn (fun w : ℝ × PhysicalSpace n => coordinateLaplacian (spatialValue u w.1) w.2)
        (positiveStrip n) := by
      unfold coordinateLaplacian
      exact continuousOn_finsetSum _ fun i _ =>
        (hDD.clm_apply (continuousOn_const (c := spatialAxis i))).clm_apply continuousOn_const
    exact hcL.add hreact
  have posOpen : IsOpen (positiveStrip n) := isOpen_Ioi.prod isOpen_univ
  have hright (t : ℝ) (ht : 0 < t) (x : PhysicalSpace n) :
      HasDerivWithinAt (fun s => spatialValue u s x) (rhs f u t x) (Ioi t) t := by
    have hnear : positiveStrip n ∈ 𝓝 (t,x) := posOpen.mem_nhds ⟨ht,trivial⟩
    have hagree :
        (fun y : ℝ × PhysicalSpace n => G y.1 y.2.1 y.2.2) =ᶠ[𝓝 (t,x)]
          (fun y : ℝ × PhysicalSpace n => f (spatialValue u y.1 y.2)) := by
      filter_upwards [hnear] with y hy
      have hpos : 0 < y.1 := hy.1
      change f (if 0 < y.1 then u y.1 y.2.1 y.2.2 else 0) = f (u y.1 y.2.1 y.2.2)
      simp [hpos]
    have hcG : ContinuousAt (fun y : ℝ × PhysicalSpace n => G y.1 y.2.1 y.2.2) (t,x) :=
      (hreact.continuousAt hnear).congr_of_eventuallyEq hagree
    have hsource := heat_source_average_tendsto (G := G) hGmeas hGb hcG
    have hnext := (hgenerator t ht x).add hsource
    have htG : G t x.1 x.2 = f (spatialValue u t x) := by
      change f (if 0 < t then u t x.1 x.2 else 0) = f (u t x.1 x.2)
      simp [ht]
    rw [htG] at hnext
    apply right_time_derivative_of_increment
    apply hnext.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk0 : 0 < k := hk
    have he := hu.restart hf hγ ht (show t ≤ t+k by linarith) x.1 x.2
    have hint : (∫ s in Ioo t (t+k), heat (t+k-s) (fun q w => f (u s q w)) x.1 x.2) =
        ∫ s in Ioo t (t+k), heat (t+k-s) (G s) x.1 x.2 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      simp [G, ht.trans hs.1]
    rw [hint, add_sub_cancel_left] at he
    change (heat k (u t) x.1 x.2 - u t x.1 x.2) / k +
        (∫ s in Ioo t (t+k), heat (t+k-s) (G s) x.1 x.2) / k =
        (u (t+k) x.1 x.2 - u t x.1 x.2) / k
    rw [he]
    ring
  refine ⟨hspace, ?_⟩
  intro t ht x
  apply spacetime_hasFDerivAt (v := spatialValue u)
    (a := rhs f u) (b := fun s y => fderiv ℝ (spatialValue u s) y) ?_ ?_ rhsCont hD ht x
  · intro s hs y
    have path : Continuous (fun z : ℝ => (z,y)) := continuous_id.prodMk continuous_const
    have hmap : MapsTo (fun z : ℝ => (z,y)) (Ioi 0) (positiveStrip n) := fun _ hz => ⟨hz,trivial⟩
    exact hasDerivAt_of_positive_time_right (hcont.comp path.continuousOn hmap)
      (rhsCont.comp path.continuousOn hmap) (fun z hz => hright z hz y) hs
  · intro s hs y
    exact ((hspace s hs).differentiable (by decide) y).hasFDerivAt

end HYM080
