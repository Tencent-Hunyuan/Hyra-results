module

public import HYM032.Proofs.RegionConjugacy
public import HYM032.Proofs.RadiusHomeomorph
public import HYM032.Proofs.LocalDiffeomorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM032.Construction

def curveRegion (r : ℝ) (f : ℝ → Plane) : Set Plane :=
  (fun x => r • thetaEquiv.symm x) '' tangentRegion (normalizeCurve r f)

/-- Genuine invariant convex regions, with their full smooth boundary and
arbitrarily small normalized C2 error retained for subsequent image estimates. -/
theorem actual_invariant_region_data (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (r ξ : ℝ) (f : ℝ → Plane),
      0 < r ∧ r < η ∧ ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∀ t, localT (f t)=f (t+ξ)) ∧
      (∀ n ≤ 2, ∀ t, ‖iteratedDeriv n (fun s => normalizeCurve r f s-circlePoint 1 s) t‖ ≤ ε) ∧
      IsCompact (curveRegion r f) ∧ Convex ℝ (curveRegion r f) ∧
      (0:Plane) ∈ interior (curveRegion r f) ∧
      frontier (curveRegion r f)=range f ∧ localT '' curveRegion r f=curveRegion r f ∧
      ∀ x ∈ curveRegion r f, ‖x‖ ≤ 3*r*‖thetaEquiv.symm.toContinuousLinearMap‖ := by
  let N := ‖thetaEquiv.symm.toContinuousLinearMap‖
  have hN : 0 ≤ N := norm_nonneg _
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (localTPartialHomeomorph.open_source.mem_nhds localTPartialHomeomorph_zero_source)
  let η' := min η (δ/(3*N+1))
  have hη' : 0 < η' := lt_min hη (by positivity)
  obtain ⟨r,ξ,f,hr,hrη,hf,hp,hinv,hb⟩ :=
    normalized_invariant_curves η' (min ε (1/100)) hη' (lt_min hε (by norm_num))
  let g := normalizeCurve r f
  let H := radiusHomeomorph r hr.ne'
  have hg := normalizeCurve_smooth (r:=r) hf
  have hpg := normalizeCurve_periodic (r:=r) hp
  have hsmall (n : ℕ) (hn : n ≤ 2) (t : ℝ) :
      ‖iteratedDeriv n (fun s => g s-circlePoint 1 s) t‖ ≤ 1/100 :=
    (hb n hn t).trans (min_le_right _ _)
  have h₀ : ∀ t, ‖g t-circlePoint 1 t‖ ≤ 1/100 := by simpa only [iteratedDeriv_zero] using hsmall 0 (by norm_num)
  have h₁ : ∀ t, ‖deriv (fun s => g s-circlePoint 1 s) t‖ ≤ 1/100 := by simpa only [iteratedDeriv_one] using hsmall 1 (by norm_num)
  have h₂ : ∀ t, ‖iteratedDeriv 2 (fun s => g s-circlePoint 1 s) t‖ ≤ 1/100 := hsmall 2 le_rfl
  obtain ⟨hc,hconv,hzero,hfront,hbound⟩ := near_circle_convex_body hg hpg h₀ h₁ h₂
  have heq : curveRegion r f=H '' tangentRegion g := rfl
  have hscale (x : Plane) (hx : x ∈ tangentRegion g) : ‖H x‖ ≤ 3*r*N := by
    have hh := (radiusHomeomorph_norm_bound hr x).trans
      (mul_le_mul_of_nonneg_left (hbound x hx) (mul_nonneg hr.le hN))
    nlinarith
  have hs (x : Plane) (hx : x ∈ tangentRegion g) : H x ∈ localTPartialHomeomorph.source := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right]
    have hh := (lt_div_iff₀ (by positivity : 0 < 3*N+1)).mp (hrη.trans_le (min_le_right _ _))
    have hh' := hscale x hx
    nlinarith
  have he : localTPartialHomeomorph '' (H '' tangentRegion g)=H '' tangentRegion g := by
    apply invariant_region_from_conjugate_boundary localTPartialHomeomorph H hg hpg h₀ h₁ h₂ hs
    · simp [H]
    · intro t
      simpa only [H,g,radiusHomeomorph_normalize,localTPartialHomeomorph_apply] using hinv t
  refine ⟨r,ξ,f,hr,hrη.trans_le (min_le_left _ _),hf,hp,hinv,
    fun n hn t => (hb n hn t).trans (min_le_left _ _),?_,?_,?_,?_,?_,?_⟩
  · rw [heq]
    exact hc.image H.continuous
  · change Convex ℝ ((r • thetaEquiv.symm.toContinuousLinearMap).toLinearMap '' tangentRegion g)
    exact hconv.linear_image _
  · rw [heq,← H.image_interior]
    exact ⟨0,hzero,by simp [H]⟩
  · rw [heq,← H.image_frontier,hfront,← range_comp]
    congr 1
    funext t
    exact radiusHomeomorph_normalize hr.ne' f t
  · simpa only [heq,localTPartialHomeomorph_apply] using he
  · rw [heq]
    rintro x ⟨y,hy,rfl⟩
    exact hscale y hy

end HYM032.Construction
