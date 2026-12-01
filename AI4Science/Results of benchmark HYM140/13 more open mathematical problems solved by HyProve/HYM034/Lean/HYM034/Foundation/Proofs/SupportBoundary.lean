module

public import HYM034.Foundation.Proofs.SupportRegion

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff

namespace HYM034.Foundation.Construction

theorem tangentRegion_interior_of_strict {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f 1) {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ t, ‖deriv f t‖ ≤ N) {x : Plane}
    (hstrict : ∀ t, 0 < areaForm (deriv f t) (x-f t)) :
    x ∈ interior (tangentRegion f) := by
  let g := fun t => areaForm (deriv f t) (x-f t)
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hg : Continuous g := by dsimp [g,areaForm]; fun_prop
  have hp : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    rw [hper t,periodic_deriv hper t]
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hg.continuousOn
  apply tangentRegion_interior_of_margin hN (hstrict u) hbound
  intro t
  obtain ⟨v,hv,he⟩ := periodic_to_interval hp 0 t
  change g u ≤ g t
  rw [← he]
  exact hmin ⟨hv.1,by linarith [hv.2]⟩

theorem areaForm_pair_nondegenerate {v w z : Plane}
    (hd : areaForm v w ≠ 0) (h₁ : areaForm v z=0) (h₂ : areaForm w z=0) : z=0 := by
  have hz₁ : areaForm v w*z.1=0 := by
    dsimp [areaForm] at *
    linear_combination w.1*h₁-v.1*h₂
  have hz₂ : areaForm v w*z.2=0 := by
    dsimp [areaForm] at *
    linear_combination w.2*h₁-v.2*h₂
  exact Prod.ext ((mul_eq_zero.mp hz₁).resolve_left hd) ((mul_eq_zero.mp hz₂).resolve_left hd)

theorem tangent_support_hasDerivAt {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (x : Plane) (t : ℝ) :
    HasDerivAt (fun s => areaForm (deriv f s) (x-f s))
      (areaForm (iteratedDeriv 2 f t) (x-f t)) t := by
  have hd := (hf.differentiable (by simp) t).hasDerivAt
  have hd' : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    have hh := (hf.differentiable_iteratedDeriv 1 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1) t).hasDerivAt
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using hh
  have hd1 : HasDerivAt (fun s => (f s).1) (deriv f t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hd2 : HasDerivAt (fun s => (f s).2) (deriv f t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have he1 : HasDerivAt (fun s => (deriv f s).1) (iteratedDeriv 2 f t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd'
  have he2 : HasDerivAt (fun s => (deriv f s).2) (iteratedDeriv 2 f t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd'
  have hh := (he1.mul ((hasDerivAt_const t x.2).sub hd2)).sub
    (he2.mul ((hasDerivAt_const t x.1).sub hd1))
  convert! hh using 1
  dsimp [areaForm]; ring

theorem tangentRegion_frontier_subset {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f 1) {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ t, ‖deriv f t‖ ≤ N)
    (hcurv : ∀ t, 0 < areaForm (deriv f t) (iteratedDeriv 2 f t)) :
    frontier (tangentRegion f) ⊆ range f := by
  intro x hx
  have hxR : x ∈ tangentRegion f := (tangentRegion_closed f).frontier_subset hx
  have hnint : x ∉ interior (tangentRegion f) := hx.2
  have hex : ∃ t, areaForm (deriv f t) (x-f t)=0 := by
    by_contra hn
    push Not at hn
    exact hnint (tangentRegion_interior_of_strict hf hper hN hbound
      (fun t => lt_of_le_of_ne (hxR t) (Ne.symm (hn t))))
  obtain ⟨t,ht⟩ := hex
  have hmin : IsLocalMin (fun s => areaForm (deriv f s) (x-f s)) t :=
    Filter.Eventually.of_forall (fun s => by dsimp; rw [ht]; exact hxR s)
  have hz := hmin.hasDerivAt_eq_zero (tangent_support_hasDerivAt hf x t)
  have he := areaForm_pair_nondegenerate (hcurv t).ne' ht hz
  exact ⟨t,(sub_eq_zero.mp he).symm⟩


theorem tangentRegion_boundary_of_contact {f : ℝ → Plane} {x : Plane}
    (hx : x ∈ tangentRegion f) {t : ℝ}
    (ht : areaForm (deriv f t) (x-f t)=0) (hv : deriv f t ≠ 0) :
    x ∈ frontier (tangentRegion f) := by
  refine ⟨subset_closure hx,?_⟩
  intro hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let v := deriv f t
  let w : Plane := (v.2,-v.1)
  let δ := ε/(2*(‖w‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let y := x+δ • w
  have hy : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖x+δ • w-x‖ < ε
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hh : δ*(2*(‖w‖+1))=ε := by dsimp [δ]; field_simp
    nlinarith [norm_nonneg w]
  have hyt := hball hy t
  have hs : 0 < v.1^2+v.2^2 := by
    by_contra hn
    have h1 := sq_nonneg v.1
    have h2 := sq_nonneg v.2
    have he : v=0 := Prod.ext (by change v.1=0; nlinarith) (by change v.2=0; nlinarith)
    exact hv he
  have he : areaForm (deriv f t) (y-f t) = -δ*(v.1^2+v.2^2) := by
    dsimp [y,w,areaForm] at *
    linear_combination ht
  rw [he] at hyt
  nlinarith [mul_pos hδ hs]

theorem tangentRegion_frontier_eq {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (hper : Function.Periodic f 1) {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ t, ‖deriv f t‖ ≤ N)
    (hcurv : ∀ t, 0 < areaForm (deriv f t) (iteratedDeriv 2 f t))
    (hcontain : range f ⊆ tangentRegion f) :
    frontier (tangentRegion f) = range f := by
  apply Subset.antisymm (tangentRegion_frontier_subset hf hper hN hbound hcurv)
  rintro x ⟨t,rfl⟩
  apply tangentRegion_boundary_of_contact (t:=t) (hcontain (mem_range_self t))
  · simp [areaForm]
  · intro he
    have hh := hcurv t
    simp [he,areaForm] at hh

end HYM034.Foundation.Construction
