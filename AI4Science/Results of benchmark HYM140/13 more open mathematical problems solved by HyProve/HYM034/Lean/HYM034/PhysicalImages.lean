module

public import HYM034.OvalGeometry
public import HYM034.Region
public import HYM034.Foundation.Proofs.ImageRegionFromBoundary
public import HYM034.Foundation.Proofs.LocalDiffeomorphism
public import HYM034.Foundation.Proofs.RadiusHomeomorph

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
open scoped Topology ContDiff
namespace HYM034.Weighted

theorem firstShear_eq : firstShear = V := by funext x; simp [firstShear,yShear,V,sub_eq_add_neg]

def firstEquiv : Plane ≃L[ℝ] Plane where
  toFun := dV
  invFun := VInv
  map_add' := dV.map_add
  map_smul' := dV.map_smul
  left_inv := VInv_V
  right_inv := V_VInv
  continuous_toFun := dV.continuous
  continuous_invFun := by unfold VInv; fun_prop

theorem analyticAt_physical (α : ℝ) : AnalyticAt ℝ (physical α) 0 := by
  have hb : AnalyticAt ℝ (fun x : Plane => 1+α*x.2) 0 := by fun_prop
  have hy := (analyticAt_power α⁻¹ zero_lt_one).comp_of_eq hb (by simp)
  exact (_root_.analyticAt_fst.mul hy).prod hy

theorem deriv_physical {α : ℝ} (hα : 0 < α) :
    HasFDerivAt (physical α) (ContinuousLinearMap.id ℝ Plane) 0 := by
  have hbase : HasDerivAt (fun t : ℝ => 1+α*t) α 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul α).const_add 1
  have hy₀ : HasDerivAt (height α) 1 0 := by
    have h := (Real.hasDerivAt_rpow_const (x := 1+α*0) (p := α⁻¹) (Or.inl (by simp))).comp (0:ℝ) hbase
    unfold height
    convert h using 1 <;> first | rfl | simp [hα.ne']
  have hy := hy₀.comp_hasFDerivAt_of_eq (0:Plane) (hasFDerivAt_snd (𝕜 := ℝ)) rfl
  have hx := (hasFDerivAt_fst (p := (0:Plane)) (𝕜 := ℝ)).mul hy
  apply (hx.prodMk hy).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  ext <;> simp [height]

def imageMap (α : ℝ) (b : Bool) (x : Plane) := if b then physical α (firstShear x) else physical α x
def imageLinear (b : Bool) : Plane ≃L[ℝ] Plane := if b then firstEquiv else ContinuousLinearEquiv.refl ℝ Plane

theorem analyticAt_imageMap (α : ℝ) (b : Bool) : AnalyticAt ℝ (imageMap α b) 0 := by
  cases b
  · exact analyticAt_physical α
  · rw [show imageMap α true = physical α ∘ firstEquiv from by funext x; simp [imageMap,firstShear_eq]; rfl]
    exact (analyticAt_physical α).comp_of_eq (firstEquiv.analyticAt _) (map_zero _)

theorem deriv_imageMap {α : ℝ} (hα : 0 < α) (b : Bool) :
    HasFDerivAt (imageMap α b) (imageLinear b).toContinuousLinearMap 0 := by
  cases b
  · exact deriv_physical hα
  · rw [show imageMap α true = physical α ∘ firstEquiv from by funext x; simp [imageMap,firstShear_eq]; rfl]
    have hp : HasFDerivAt (physical α) (ContinuousLinearMap.id ℝ Plane) (firstEquiv 0) := by simpa using deriv_physical hα
    exact hp.comp (0:Plane) firstEquiv.hasFDerivAt

def imageGerm {α : ℝ} (hα : 0 < α) (b : Bool) : OpenPartialHomeomorph Plane Plane :=
  (show HasStrictFDerivAt (imageMap α b) (imageLinear b).toContinuousLinearMap (0:Plane)
    from (deriv_imageMap hα b).fderiv ▸ (analyticAt_imageMap α b).hasStrictFDerivAt).toOpenPartialHomeomorph (imageMap α b)

theorem imageGerm_zero_source {α : ℝ} (hα : 0 < α) (b : Bool) : (0:Plane) ∈ (imageGerm hα b).source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

def dynamicsGerm {α : ℝ} (hα : 0 < α) : OpenPartialHomeomorph Plane Plane :=
  (show HasStrictFDerivAt (dynamics α) linearTEquiv.toContinuousLinearMap (0:Plane)
    from by
      have h := (analyticAt_dynamics α).hasStrictFDerivAt
      rw [(deriv_dynamics_zero hα).fderiv] at h
      exact h).toOpenPartialHomeomorph (dynamics α)

theorem dynamicsGerm_zero_source {α : ℝ} (hα : 0 < α) : (0:Plane) ∈ (dynamicsGerm hα).source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

def undoDerivative (e : Plane → Plane) (L : Plane ≃L[ℝ] Plane) (x : Plane) :=
  thetaEquiv (L.symm (e x-e 0))

theorem near_image {e : Plane → Plane} {L : Plane ≃L[ℝ] Plane}
    (ha : AnalyticAt ℝ e 0) (hd : HasFDerivAt e L.toContinuousLinearMap 0)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ f : ℝ → Plane,
      CurveBound s (fun t => f t-thetaEquiv.symm (circlePoint r t)) (C*r^2) →
      NearCircle (fun t => r⁻¹ • undoDerivative e L (f t)) := by
  have hz : AnalyticAt ℝ (fun x => e x-e 0) 0 := ha.sub analyticAt_const
  have hcomp : AnalyticAt ℝ (undoDerivative e L) 0 :=
    (thetaEquiv.analyticAt _).comp (f := fun x => L.symm (e x-e 0)) ((L.symm.analyticAt _).comp hz)
  have hc := thetaEquiv.hasFDerivAt.comp (f := fun x => L.symm (e x-e 0)) (0:Plane)
    (L.symm.hasFDerivAt.comp (f := fun x => e x-e 0) (0:Plane) (hd.sub_const _))
  have hder : HasFDerivAt (undoDerivative e L) thetaEquiv.toContinuousLinearMap (0:Plane) := by
    apply hc.congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    simp
  exact normalized_image_near_circle hcomp (by simp [undoDerivative]) hder hs hC

private def outputChart (e : Plane → Plane) (L : Plane ≃L[ℝ] Plane) (r : ℝ) (hr : r ≠ 0) :=
  (radiusHomeomorph r hr).trans (L.toHomeomorph.trans (Homeomorph.addLeft (e 0)))

theorem convex_image_of_boundary (e : OpenPartialHomeomorph Plane Plane) (L : Plane ≃L[ℝ] Plane)
    {A : Set Plane} {f : ℝ → Plane} {r : ℝ} (hr : 0 < r) (hA : IsCompact A)
    (hs : A ⊆ e.source) (h0 : (0:Plane) ∈ interior A) (hf : frontier A = range f)
    (hc : NearCircle (fun t => r⁻¹ • undoDerivative e L (f t))) : Convex ℝ (e '' A) := by
  let H := outputChart e L r hr.ne'
  let c := fun t => r⁻¹ • undoDerivative e L (f t)
  have hzero : e (0:Plane) = H 0 := by simp [H,outputChart]
  have he (t : ℝ) : H (c t) = e (f t) := by
    change e 0+L (r • thetaEquiv.symm (r⁻¹ • thetaEquiv (L.symm (e (f t)- e 0)))) = e (f t)
    simp only [map_smul,ContinuousLinearEquiv.symm_apply_apply,smul_smul,mul_inv_cancel₀ hr.ne',
      one_smul,ContinuousLinearEquiv.apply_symm_apply]
    abel
  have hbound : e '' frontier A = H '' range c := by
    rw [hf,← range_comp,← range_comp]
    exact congrArg range (funext (fun t => (he t).symm))
  have hc₀ t := hc.close 0 (by decide) t
  have hc₁ t := hc.close 1 (by decide) t
  have him := image_region_from_boundary e H hA hs h0 hzero hc.smooth hc.periodic
    (fun t => by simpa only [iteratedDeriv_zero] using hc₀ t)
    (fun t => by simpa only [iteratedDeriv_one] using hc₁ t) (hc.close 2 le_rfl) hbound
  rw [him]
  let l : Plane →ₗ[ℝ] Plane := L.toLinearEquiv.toLinearMap.comp (r • thetaEquiv.symm.toLinearEquiv.toLinearMap)
  have h := ((tangentRegion_convex c).linear_image l).translate (e 0)
  change Convex ℝ ((fun x => e 0+l x) '' tangentRegion c)
  simpa only [image_image] using h

end HYM034.Weighted
