module

public import HYM034.FourierTaylor
public import HYM034.Foundation.Proofs.LocalExactness

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
open scoped Topology
namespace HYM034.KAM

/-- Fixed analytic neighborhood of a map, its area form and its primitive.
The constants here are fixed before choosing any approximate orbit. -/
structure MapBounds (F : Plane → Plane) (r M : ℝ) : Prop where
  hr : 0 < r
  hM : 0 < M
  xBounds : SecondBounds (fun z => (F z).1) r M
  yBounds : SecondBounds (fun z => (F z).2) r M
  area : ∀ z : Plane, ‖z‖ ≤ r → PreservesFormAt areaForm F z
  primitive : ∃ P : Plane → ℝ, ∀ z : Plane, ‖z‖ ≤ r → HasLiouvillePrimitiveAt F (fderiv ℝ F z) P z

private theorem restrict_second {f : Plane → ℝ} {a b A B : ℝ} (h : SecondBounds f a A)
    (hb : b ≤ a) (hB : A ≤ B) : SecondBounds f b B :=
  ⟨h.base.restrict hb hB,h.dx.restrict hb hB,h.dy.restrict hb hB⟩

theorem exists_map_bounds {F : Plane → Plane} (ha : AnalyticAt ℝ F 0)
    (hω : ∀ᶠ z in 𝓝 (0:Plane), PreservesFormAt areaForm F z) :
    ∃ r M : ℝ, MapBounds F r M := by
  obtain ⟨rx,Mx,hrx,hMx,hx⟩ := local_second_bounds ((fstL.analyticAt _).comp ha)
  obtain ⟨ry,My,hry,_,hy⟩ := local_second_bounds ((sndL.analyticAt _).comp ha)
  obtain ⟨rω,hrω,harea⟩ := Metric.eventually_nhds_iff.mp hω
  obtain ⟨rP,P,hrP,hprim⟩ := local_exactness_of_analytic_area ha hω
  let r := min (min rx ry) (min rω rP / 2)
  have hxy : r ≤ min rx ry := min_le_left _ _
  have hsmall : r < min rω rP := (min_le_right _ _).trans_lt (half_lt_self (lt_min hrω hrP))
  refine ⟨r,max Mx My,lt_min (lt_min hrx hry) (half_pos (lt_min hrω hrP)),hMx.trans_le (le_max_left _ _),
    restrict_second hx (hxy.trans (min_le_left _ _)) (le_max_left _ _),
    restrict_second hy (hxy.trans (min_le_right _ _)) (le_max_right _ _),?_,⟨P,?_⟩⟩
  · intro z hz
    exact harea (by rw [dist_zero_right]; exact hz.trans_lt (hsmall.trans_le (min_le_left _ _)))
  · intro z hz
    exact hprim z (by rw [Metric.mem_ball,dist_zero_right]; exact hz.trans_lt (hsmall.trans_le (min_le_right _ _)))

private theorem linear_scalar {f : Plane → ℝ} {s r M D : ℝ} {X V : ℝ → Plane}
    (hf : ScalarBounds f r M) (hs : 0 ≤ s) (hX : CurveBound s X r) (hV : CurveBound s V D) :
    HasBound s (fun t => fderiv ℝ f (X t) (V t)) (2*M*D) := by
  simp_rw [partial_sum]
  rw [show 2*M*D = M*D+M*D by ring]
  exact ((hf.dx hs hX).mul hs hV.1).add hs ((hf.dy hs hX).mul hs hV.2)

private theorem component_derivative {F : Plane → Plane} {z : Plane} (hf : DifferentiableAt ℝ F z) (v : Plane) :
    (fderiv ℝ F z v).1 = fderiv ℝ (fun w => (F w).1) z v ∧
    (fderiv ℝ F z v).2 = fderiv ℝ (fun w => (F w).2) z v := by
  exact ⟨(congrArg (fun L : Plane →L[ℝ] ℝ => L v) ((fstL.hasFDerivAt.comp z hf.hasFDerivAt).fderiv)).symm,
    (congrArg (fun L : Plane →L[ℝ] ℝ => L v) ((sndL.hasFDerivAt.comp z hf.hasFDerivAt).fderiv)).symm⟩

theorem MapBounds.linear {F : Plane → Plane} {s r M D : ℝ} (hm : MapBounds F r M)
    {X V : ℝ → Plane} (hs : 0 ≤ s) (hX : CurveBound s X r) (hV : CurveBound s V D) :
    CurveBound s (fun t => fderiv ℝ F (X t) (V t)) (2*M*D) := by
  have he t := component_derivative (hm.area _ (hX.norm_le hs t)).1 (V t)
  constructor
  · simp only [fun t => (he t).1]
    exact linear_scalar hm.xBounds.base hs hX hV
  · simp only [fun t => (he t).2]
    exact linear_scalar hm.yBounds.base hs hX hV

theorem MapBounds.remainder {F : Plane → Plane} {s r M D : ℝ} (hm : MapBounds F r M)
    {X Y : ℝ → Plane} (hs : 0 < s) (hD : 0 ≤ D) (hX : CurveBound s X r) (hY : CurveBound s Y r)
    (hΔ : CurveBound s (fun t => Y t-X t) D) :
    CurveBound s (fun t => F (Y t)-F (X t)-fderiv ℝ F (X t) (Y t-X t)) (4*M*D^2) := by
  have he t := component_derivative (hm.area _ (hX.norm_le hs.le t)).1 (Y t-X t)
  constructor
  · simp only [Prod.fst_sub, fun t => (he t).1]
    exact taylor_bound hm.xBounds hs hD hX hY hΔ
  · simp only [Prod.snd_sub,fun t => (he t).2]
    exact taylor_bound hm.yBounds hs hD hX hY hΔ

private theorem scalar_linear_difference {f : Plane → ℝ} {s r M E D : ℝ} {X Y V : ℝ → Plane}
    (hf : SecondBounds f r M) (hs : 0 < s) (hX : CurveBound s X r) (hY : CurveBound s Y r)
    (hΔ : CurveBound s (fun t => Y t-X t) E) (hV : CurveBound s V D) :
    HasBound s (fun t => fderiv ℝ f (Y t) (V t) - fderiv ℝ f (X t) (V t)) (4*M*E*D) := by
  have h₁ := (difference_bound hf.dx hs hX hY hΔ).mul hs.le hV.1
  have h₂ := (difference_bound hf.dy hs hX hY hΔ).mul hs.le hV.2
  convert h₁.add hs.le h₂ using 1
  · funext t
    simp only [partial_sum]
    ring
  · ring

theorem MapBounds.linear_difference {F : Plane → Plane} {s r M E D : ℝ} (hm : MapBounds F r M)
    {X Y V : ℝ → Plane} (hs : 0 < s) (hX : CurveBound s X r) (hY : CurveBound s Y r)
    (hΔ : CurveBound s (fun t => Y t-X t) E) (hV : CurveBound s V D) :
    CurveBound s (fun t => fderiv ℝ F (Y t) (V t)-fderiv ℝ F (X t) (V t)) (4*M*E*D) := by
  have he t := component_derivative (hm.area _ (hX.norm_le hs.le t)).1 (V t)
  have he' t := component_derivative (hm.area _ (hY.norm_le hs.le t)).1 (V t)
  constructor
  · simp only [Prod.fst_sub,fun t => (he t).1,fun t => (he' t).1]
    exact scalar_linear_difference hm.xBounds hs hX hY hΔ hV
  · simp only [Prod.snd_sub,fun t => (he t).2,fun t => (he' t).2]
    exact scalar_linear_difference hm.yBounds hs hX hY hΔ hV

end HYM034.KAM
