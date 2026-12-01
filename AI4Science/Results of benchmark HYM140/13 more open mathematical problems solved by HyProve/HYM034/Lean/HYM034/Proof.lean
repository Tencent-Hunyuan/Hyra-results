module

public import HYM034.PhysicalImages

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
open scoped Topology ContDiff
namespace HYM034.Weighted

/-- The weighted shear really has a filled invariant oval whose two physical
images are convex. The sources are the origin and (1,0). -/
theorem planar_pair {α : ℝ} (hα : 0 < α) : StandardPlanarPair α := by
  obtain ⟨s,C,hs,hC,hfamily⟩ := invariant_family hα
  obtain ⟨δ₀,hδ₀,central⟩ := normalized_image_near_circle (thetaEquiv.analyticAt (0:Plane))
    (map_zero thetaEquiv) thetaEquiv.hasFDerivAt hs hC
  obtain ⟨δ₁,hδ₁,image₁⟩ := near_image (analyticAt_imageMap α false) (deriv_imageMap hα false) hs hC
  obtain ⟨δ₂,hδ₂,image₂⟩ := near_image (analyticAt_imageMap α true) (deriv_imageMap hα true) hs hC
  let T := dynamicsGerm hα
  let e := imageGerm hα
  have hU : ∀ᶠ x in 𝓝 (0:Plane), x ∈ T.source :=
    T.open_source.mem_nhds (dynamicsGerm_zero_source hα)
  have h₁ : ∀ᶠ x in 𝓝 (0:Plane), x ∈ (e false).source :=
    (e false).open_source.mem_nhds (imageGerm_zero_source hα false)
  have h₂ : ∀ᶠ x in 𝓝 (0:Plane), x ∈ (e true).source :=
    (e true).open_source.mem_nhds (imageGerm_zero_source hα true)
  have hb : Continuous (fun x : Plane => 1 + α*x.2) := by fun_prop
  have hb' : Continuous (fun x : Plane => 1 + α*(firstShear x).2) := hb.comp (firstShear_eq ▸ continuous_V)
  have hy := (hb.tendsto (0:Plane)).eventually (lt_mem_nhds (by simp : 0 < 1 + α*(0:Plane).2))
  have hz := (hb'.tendsto (0:Plane)).eventually (lt_mem_nhds (by simp [firstShear,yShear] : 0 < 1 + α*(firstShear (0:Plane)).2))
  obtain ⟨ε,hε,hlocal⟩ := Metric.eventually_nhds_iff.mp (hU.and (h₁.and (h₂.and (hy.and hz))))
  let N := ‖thetaEquiv.symm.toContinuousLinearMap‖
  have hN : 0 ≤ N := norm_nonneg _
  let η := min δ₀ (min δ₁ (min δ₂ (ε/(3*N+1))))
  have hη : 0 < η := lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ (div_pos hε (by positivity))))
  obtain ⟨r,ξ,f,hr,hrη,hinv,hf⟩ := hfamily η hη
  have hr₁ := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr₂ := hrη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrε := hrη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let g := normalizeCurve r f
  let H := radiusHomeomorph r hr.ne'
  have hc : NearCircle g := central r hr (hrη.trans_le (min_le_left _ _)) f hf
  have hzero (t : ℝ) : ‖g t-circlePoint 1 t‖ ≤ 1/100 := by simpa only [iteratedDeriv_zero] using hc.close 0 (by decide) t
  have hone (t : ℝ) : ‖deriv (fun x => g x-circlePoint 1 x) t‖ ≤ 1/100 := by simpa only [iteratedDeriv_one] using hc.close 1 (by decide) t
  have htwo := hc.close 2 le_rfl
  obtain ⟨hcompact,_,hcenter,hfront,hbound⟩ := near_circle_convex_body hc.smooth hc.periodic hzero hone htwo
  let A := H '' tangentRegion g
  have hsmall {z : Plane} (hz : z ∈ tangentRegion g) : dist (H z) 0 < ε := by
    rw [dist_zero_right]
    have hh := (radiusHomeomorph_norm_bound hr z).trans (mul_le_mul_of_nonneg_left (hbound z hz) (mul_nonneg hr.le hN))
    have h := (lt_div_iff₀ (by positivity : 0 < 3*N+1)).mp hrε
    change ‖H z‖ ≤ r*N*3 at hh
    linarith
  have hsource z (hz : z ∈ A) :
      z ∈ T.source ∧ z ∈ (e false).source ∧ z ∈ (e true).source ∧
      0 < 1+α*z.2 ∧ 0 < 1+α*(firstShear z).2 := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact hlocal (hsmall hx)
  have hA := hcompact.image H.continuous
  have hO : (0:Plane) ∈ interior A := by
    change 0 ∈ interior (H '' tangentRegion g)
    rw [← H.image_interior]
    exact ⟨0,hcenter,radiusHomeomorph_zero r hr.ne'⟩
  have hboundary : frontier A = range f := by
    change frontier (H '' tangentRegion g) = _
    rw [← H.image_frontier,hfront,← range_comp]
    exact congrArg range (funext (radiusHomeomorph_normalize hr.ne' f))
  have hT : dynamics α '' A = A := by
    apply invariant_region_from_conjugate_boundary T H hc.smooth hc.periodic hzero hone htwo
    · intro x hx
      exact (hsource _ (mem_image_of_mem H hx)).1
    · change dynamics α (H 0) = H 0
      simp [H]
    · intro t
      change dynamics α (radiusHomeomorph r hr.ne' (normalizeCurve r f t)) =
        radiusHomeomorph r hr.ne' (normalizeCurve r f (t+ξ))
      simpa only [radiusHomeomorph_normalize] using hinv t
  have hphys : Convex ℝ (physical α '' A) :=
    convex_image_of_boundary (e false) (imageLinear false) hr hA (fun z hz => (hsource z hz).2.1)
      hO hboundary (image₁ r hr hr₁ f hf)
  have hV : Convex ℝ (physical α '' (firstShear '' A)) := by
    rw [image_image]
    exact convex_image_of_boundary (e true) (imageLinear true) hr hA
      (fun z hz => (hsource z hz).2.2.1) hO hboundary (image₂ r hr hr₂ f hf)
  apply standardPlanarPair_of_invariant hα hA ⟨0,hO⟩ (fun z hz => (hsource z hz).2.2.2.1) _ hT hphys hV
  rintro _ ⟨z,hz,rfl⟩
  exact (hsource z hz).2.2.2.2

end HYM034.Weighted

namespace HYM034

/-- For every positive order and Euclidean dimension at least two, each
prescribed pair of distinct sources has two different convex bodies giving
equal chord functions at both sources in spherical almost every direction. -/
theorem two_source_nonuniqueness : HyProverTarget :=
  hyProverTarget_of_planar (fun _ hα => Weighted.planar_pair hα)

theorem planar_exponent_one :
    ∃ (K L : Set HYM034.Foundation.Plane) (p₁ p₂ : HYM034.Foundation.Plane),
      HYM034.Foundation.IsPlanarConvexBody K ∧ HYM034.Foundation.IsPlanarConvexBody L ∧
      p₁ ≠ p₂ ∧ K ≠ L ∧ SameChordAE 1 K L p₁ ∧ SameChordAE 1 K L p₂ := by
  obtain ⟨K, L, hK, hL, hne, _, _, hdata⟩ := Weighted.planar_pair (α := 1) zero_lt_one
  have h (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) : SameChordAE 1 K L (a, 0) :=
    Filter.Eventually.of_forall fun θ => hdata a ha (HYM034.Foundation.angleDirection θ)
  exact ⟨K, L, (0, 0), (1, 0), hK, hL, by norm_num, hne, h 0 (by simp), h 1 (by simp)⟩

theorem not_universal_planar_uniqueness :
    ¬ (∀ α : ℝ, 0 < α → ∀ (K L : Set HYM034.Foundation.Plane) (p₁ p₂ : HYM034.Foundation.Plane),
        HYM034.Foundation.IsPlanarConvexBody K → HYM034.Foundation.IsPlanarConvexBody L → p₁ ≠ p₂ →
        SameChordAE α K L p₁ → SameChordAE α K L p₂ → K = L) := by
  obtain ⟨K,L,p₁,p₂,hK,hL,hp,hd,h₁,h₂⟩ := planar_exponent_one
  intro unique
  exact hd (unique 1 zero_lt_one K L p₁ p₂ hK hL hp h₁ h₂)

theorem not_universal_determination : ¬ UniversalDetermination := by
  intro unique
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (Space 2)
  obtain ⟨K, L, hK, hL, hne, hdata⟩ :=
    two_source_nonuniqueness 1 zero_lt_one 2 (by norm_num) p q hpq
  exact hne (unique 1 zero_lt_one 2 (by norm_num) K L p q hK hL hpq hdata)

end HYM034
