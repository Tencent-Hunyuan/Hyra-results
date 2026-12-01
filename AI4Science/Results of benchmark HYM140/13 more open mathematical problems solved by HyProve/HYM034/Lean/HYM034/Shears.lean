module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import HYM034.Basic
public import HYM034.Foundation.Proofs.LocalExactness

@[expose] public section

/-! Centered weighted coordinates. If the physical height is y, the
action coordinate used here is (y^α - 1)/α. The fixed point is the origin. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

def height (α t : ℝ) : ℝ := (1 + α * t) ^ α⁻¹
def displacement (α t : ℝ) : ℝ := 1 - (1 + α * t) ^ (-α⁻¹)
def physical (α : ℝ) (x : Plane) : Plane := (x.1 * height α x.2, height α x.2)

def xShear (k : ℝ → ℝ) (x : Plane) : Plane := (x.1 + k x.2, x.2)
def yShear (k : ℝ → ℝ) (x : Plane) : Plane := (x.1, x.2 + k x.1)

def firstShear : Plane → Plane := yShear (fun s => -s)
def secondChart (α : ℝ) : Plane → Plane := xShear (displacement α)
def secondChartInv (α : ℝ) : Plane → Plane := xShear (fun t => -displacement α t)
def secondShear (α : ℝ) : Plane → Plane :=
  secondChartInv α ∘ yShear (fun s => s / 2) ∘ secondChart α
def dynamics (α : ℝ) : Plane → Plane :=
  secondChartInv α ∘ yShear (fun s => -(s / 2)) ∘ secondChart α ∘ firstShear

@[simp] theorem displacement_zero (α : ℝ) : displacement α 0 = 0 := by simp [displacement]
@[simp] theorem dynamics_zero (α : ℝ) : dynamics α 0 = 0 := by
  simp [dynamics, secondChartInv, secondChart, firstShear, xShear, yShear, Function.comp_def]

theorem shears_eq_on_invariant (α : ℝ) (A : Set Plane) (h : dynamics α '' A = A) :
    firstShear '' A = secondShear α '' A := by
  have cancel (x : Plane) : secondShear α (dynamics α x) = firstShear x := by
    ext <;> simp [secondShear, dynamics, firstShear, secondChart, secondChartInv, xShear, yShear]
  calc
    firstShear '' A = secondShear α '' (dynamics α '' A) := by
      rw [image_image]
      simp_rw [cancel]
    _ = _ := by rw [h]

theorem analyticAt_power (b : ℝ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun y : ℝ => y ^ b) t := by
  have he : (fun y : ℝ => y ^ b) =ᶠ[𝓝 t] fun y => Real.exp (Real.log y * b) := by
    filter_upwards [lt_mem_nhds ht] with y hy using Real.rpow_def_of_pos hy b
  have hp : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y * b)) t := by
    fun_prop (disch := positivity)
  exact hp.congr he.symm

theorem analyticAt_displacement (α : ℝ) {t : ℝ} (ht : 0 < 1 + α * t) :
    AnalyticAt ℝ (displacement α) t := by
  have hb : AnalyticAt ℝ (fun s : ℝ => 1 + α * s) t := by fun_prop
  exact analyticAt_const.sub ((analyticAt_power (-α⁻¹) ht).comp_of_eq hb rfl)

theorem hasDerivAt_displacement_zero {α : ℝ} (hα : 0 < α) :
    HasDerivAt (displacement α) 1 0 := by
  have hbase : HasDerivAt (fun t : ℝ => 1 + α * t) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).const_add 1
  have hp := (Real.hasDerivAt_rpow_const (x := 1 + α * 0) (p := -α⁻¹)
    (Or.inl (by simp))).comp (0 : ℝ) hbase
  unfold displacement
  convert hp.const_sub 1 using 1 <;> simp [hα.ne']

private def dx (a : ℝ) := (fstL + a • sndL).prod sndL
private def dy (a : ℝ) := fstL.prod (sndL + a • fstL)

private theorem deriv_xShear {k : ℝ → ℝ} {x : Plane} {a : ℝ} (hk : HasDerivAt k a x.2) :
    HasFDerivAt (xShear k) (dx a) x := by
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).add
    (hk.comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ)))).prodMk hasFDerivAt_snd

private theorem deriv_yShear {k : ℝ → ℝ} {x : Plane} {a : ℝ} (hk : HasDerivAt k a x.1) :
    HasFDerivAt (yShear k) (dy a) x := by
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
    (hasFDerivAt_snd.add (hk.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ))))

private theorem area_xShear {k : ℝ → ℝ} {x : Plane} (hk : DifferentiableAt ℝ k x.2) :
    PreservesFormAt areaForm (xShear k) x := by
  have h := deriv_xShear hk.hasDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  intro v w
  rw [h.fderiv]
  simp [dx, areaForm, fstL, sndL]
  ring

private theorem area_yShear {k : ℝ → ℝ} {x : Plane} (hk : DifferentiableAt ℝ k x.1) :
    PreservesFormAt areaForm (yShear k) x := by
  have h := deriv_yShear hk.hasDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  intro v w
  rw [h.fderiv]
  simp [dy, areaForm, fstL, sndL]
  ring

private theorem analytic_xShear {k : ℝ → ℝ} {x : Plane} (hk : AnalyticAt ℝ k x.2) :
    AnalyticAt ℝ (xShear k) x :=
  (analyticAt_fst.add (hk.comp analyticAt_snd)).prod analyticAt_snd

private theorem analytic_yShear {k : ℝ → ℝ} {x : Plane} (hk : AnalyticAt ℝ k x.1) :
    AnalyticAt ℝ (yShear k) x :=
  _root_.analyticAt_fst.prod (_root_.analyticAt_snd.add (hk.comp _root_.analyticAt_fst))

private theorem germ_data (α : ℝ) :
    AnalyticAt ℝ (dynamics α) 0 ∧
    ∀ᶠ x in 𝓝 (0 : Plane), PreservesFormAt areaForm (dynamics α) x := by
  let k := displacement α
  let U := firstShear
  let B := secondChart α
  let V := yShear (fun s : ℝ => -(s / 2))
  let D := secondChartInv α
  have hk : AnalyticAt ℝ k 0 := analyticAt_displacement α (by simp)
  have hV (x : Plane) : AnalyticAt ℝ V x := analytic_yShear (by fun_prop)
  have hU (x : Plane) : AnalyticAt ℝ U x := analytic_yShear (by fun_prop)
  have hU0 : U 0 = 0 := by ext <;> simp [U, firstShear, yShear]
  have hB0 : B 0 = 0 := by ext <;> simp [B, secondChart, xShear]
  have hV0 : V 0 = 0 := by ext <;> simp [V, yShear]
  have hB : AnalyticAt ℝ B 0 := analytic_xShear hk
  have hD : AnalyticAt ℝ D 0 := analytic_xShear hk.neg
  have hBU : AnalyticAt ℝ (B ∘ U) 0 := (hU0 ▸ hB).comp (hU 0)
  have hVBU : AnalyticAt ℝ (V ∘ B ∘ U) 0 := (hV _).comp hBU
  have h0 : (V ∘ B ∘ U) 0 = 0 := by simp [hU0,hB0,hV0]
  refine ⟨(show AnalyticAt ℝ D ((V ∘ B ∘ U) 0) by rwa [h0]).comp hVBU, ?_⟩
  have htU : Tendsto U (𝓝 0) (𝓝 0) := by simpa [ContinuousAt,hU0] using (hU 0).continuousAt
  have htV : Tendsto (V ∘ B ∘ U) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, h0] using hVBU.continuousAt
  have hks : ∀ᶠ x in 𝓝 (0 : Plane), DifferentiableAt ℝ k x.2 :=
    (continuous_snd.tendsto (0 : Plane)).eventually (hk.eventually_analyticAt.mono fun _ ha => ha.differentiableAt)
  filter_upwards [htU.eventually hks, htV.eventually hks] with x h1 h2
  exact (area_xShear h2.neg).comp ((area_yShear (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => -(s/2)) _)).comp
    ((area_xShear h1).comp (area_yShear (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => -s) _))))

theorem analyticAt_dynamics (α : ℝ) : AnalyticAt ℝ (dynamics α) 0 := (germ_data α).1
theorem area_dynamics (α : ℝ) : ∀ᶠ x in 𝓝 (0 : Plane), PreservesFormAt areaForm (dynamics α) x :=
  (germ_data α).2

theorem locally_exact_dynamics (α : ℝ) :
    ∃ (r : ℝ) (P : Plane → ℝ), 0 < r ∧ ∀ x ∈ Metric.ball (0 : Plane) r,
      HasLiouvillePrimitiveAt (dynamics α) (fderiv ℝ (dynamics α) x) P x :=
  local_exactness_of_analytic_area (analyticAt_dynamics α) (area_dynamics α)

theorem deriv_dynamics_zero {α : ℝ} (hα : 0 < α) :
    HasFDerivAt (dynamics α) linearT 0 := by
  have hk := hasDerivAt_displacement_zero hα
  have hU : HasFDerivAt firstShear (dy (-1)) 0 := deriv_yShear (hasDerivAt_id (0:ℝ)).neg
  have hB : HasFDerivAt (secondChart α) (dx 1) 0 := deriv_xShear hk
  have hV : HasFDerivAt (yShear (fun s : ℝ => -(s/2))) (dy (-(1/2))) 0 :=
    deriv_yShear ((hasDerivAt_id (0:ℝ)).div_const 2).neg
  have hD : HasFDerivAt (secondChartInv α) (dx (-1)) 0 := deriv_xShear hk.neg
  have h0 : firstShear (0 : Plane) = 0 := by ext <;> simp [firstShear,yShear]
  have h1 : (secondChart α ∘ firstShear) (0 : Plane) = 0 := by ext <;> simp [h0,secondChart,xShear]
  have h2 : (yShear (fun s : ℝ => -(s/2)) ∘ secondChart α ∘ firstShear) (0 : Plane) = 0 := by
    rw [Function.comp_apply,h1]
    ext <;> simp [yShear]
  rw [← h0] at hB
  rw [← h1] at hV
  rw [← h2] at hD
  have h := hD.comp 0 (hV.comp 0 (hB.comp 0 hU))
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  ext <;> simp [dx,dy,linearT,qL,fstL,sndL] <;> ring

end HYM034.Weighted
