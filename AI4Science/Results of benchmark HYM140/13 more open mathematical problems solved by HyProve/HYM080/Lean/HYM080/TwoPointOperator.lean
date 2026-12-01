import HYM080.Coordinates
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The coupled directions in the two-point comparison. Derivatives on the
product are ordinary Fréchet derivatives. The spatial Laplacian sums over
the physical Euclidean coordinates, including the last, vertical coordinate. -/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace HYM080

def radialCoeff {n : ℕ} (e : Transverse n) (P : ℝ) : Option (Fin n) → ℝ
  | none => P
  | some i => e i

def radialStep {n : ℕ} (e : Transverse n) (P : ℝ) (i : Option (Fin n)) : ℝ :=
  (2 / (1 + P ^ 2)) * radialCoeff e P i

def reflectedAxis {n : ℕ} (e : Transverse n) (P : ℝ) (i : Option (Fin n)) :
    PhysicalSpace n :=
  spatialAxis i - radialStep e P i • (e, P)

/-- The lower point takes an ordinary spatial step. The upper transverse
point takes the horizontal component of the reflected step. -/
def coupledDirection {n : ℕ} (e : Transverse n) (P : ℝ) (i : Option (Fin n)) :
    TwoPointSpace n := (((spatialAxis i).1, (reflectedAxis e P i).1), (spatialAxis i).2)

theorem radialCoeff_decomposition {n : ℕ} (e : Transverse n) (P : ℝ) :
    ∑ i : Option (Fin n), radialCoeff e P i • spatialAxis i = (e, P) := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, radialCoeff, spatialAxis,
      smul_zero, zero_add]
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr e
  · simp [radialCoeff, spatialAxis, Prod.snd_sum]

theorem radialCoeff_sq_sum {n : ℕ} (e : Transverse n) (P : ℝ) (he : ‖e‖ = 1) :
    ∑ i : Option (Fin n), (radialCoeff e P i) ^ 2 = 1 + P ^ 2 := by
  rw [Fintype.sum_option]
  change P ^ 2 + ∑ i, (e i) ^ 2 = 1 + P ^ 2
  rw [← EuclideanSpace.real_norm_sq_eq, he]
  ring

theorem radialStep_sq_sum {n : ℕ} {e : Transverse n} (he : ‖e‖ = 1) (P : ℝ) :
    ∑ i : Option (Fin n), (radialStep e P i) ^ 2 = 4 / (1 + P ^ 2) := by
  simp only [radialStep, mul_pow, ← Finset.mul_sum, radialCoeff_sq_sum e P he]
  have hd : (1 + P ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem radialStep_decomposition {n : ℕ} (e : Transverse n) (P : ℝ) :
    ∑ i : Option (Fin n), radialStep e P i • spatialAxis i = (2 / (1 + P ^ 2)) • (e, P) := by
  simp only [radialStep, mul_smul, ← Finset.smul_sum, radialCoeff_decomposition]

/-- Reflection preserves the trace of any bilinear form, with no symmetry
hypothesis on that form. -/
theorem sum_reflectedAxis {n : ℕ} {e : Transverse n} (he : ‖e‖ = 1) (P : ℝ)
    (A : PhysicalSpace n →L[ℝ] PhysicalSpace n →L[ℝ] ℝ) :
    ∑ i : Option (Fin n), A (reflectedAxis e P i) (reflectedAxis e P i) =
      ∑ i : Option (Fin n), A (spatialAxis i) (spatialAxis i) := by
  let w : PhysicalSpace n := (e, P)
  have dual (T : PhysicalSpace n →L[ℝ] ℝ) :
      ∑ i : Option (Fin n), radialStep e P i * T (spatialAxis i) =
      (2 / (1 + P ^ 2)) * T w := by
    have h := congrArg (fun a : PhysicalSpace n => T a) (radialStep_decomposition e P)
    simpa only [map_sum, map_smul, smul_eq_mul, w] using h
  have left : ∑ i : Option (Fin n), radialStep e P i * A (spatialAxis i) w =
      (2 / (1 + P ^ 2)) * A w w := dual (A.flip w)
  have right : ∑ i : Option (Fin n), radialStep e P i * A w (spatialAxis i) =
      (2 / (1 + P ^ 2)) * A w w := dual (A w)
  calc
    _ = ∑ i : Option (Fin n),
        (A (spatialAxis i) (spatialAxis i) - radialStep e P i * A (spatialAxis i) w
        - radialStep e P i * A w (spatialAxis i) + (radialStep e P i) ^ 2 * A w w) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [reflectedAxis, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, w]
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        left, right, ← Finset.sum_mul, radialStep_sq_sum he P]
      ring

theorem reflectedAxis_vertical {n : ℕ} (e : Transverse n) (P : ℝ) (i : Option (Fin n)) :
    (reflectedAxis e P i).2 = (spatialAxis i).2 - P * radialStep e P i := by
  simp [reflectedAxis, mul_comm]

theorem reflectedAxis_horizontal {n : ℕ} (e : Transverse n) (P : ℝ) (i : Option (Fin n)) :
    (reflectedAxis e P i).1 = (spatialAxis i).1 - radialStep e P i • e := rfl

theorem abs_radialStep_le_two {n : ℕ} {e : Transverse n} (he : ‖e‖ = 1)
    (P : ℝ) (i : Option (Fin n)) : |radialStep e P i| ≤ 2 := by
  have hp : 0 < 1 + P ^ 2 := by positivity
  have htwo : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  cases i with
  | none =>
    have h : |P| ≤ 1 + P ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (P - 1/2), sq_nonneg (P + 1/2)]
    simp only [radialStep, radialCoeff, abs_mul, abs_div, abs_of_pos hp, htwo]
    calc 2 / (1 + P ^ 2) * |P| ≤ 2 / (1 + P ^ 2) * (1 + P ^ 2) :=
            mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 := by field_simp
  | some j =>
    have h : |e j| ≤ 1 := by simpa [he, Real.norm_eq_abs] using PiLp.norm_apply_le e j
    simp only [radialStep, radialCoeff, abs_mul, abs_div, abs_of_pos hp, htwo]
    calc 2 / (1 + P ^ 2) * |e j| ≤ 2 / (1 + P ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 2 := by rw [mul_one, div_le_iff₀ hp]; nlinarith [sq_nonneg P]

theorem coupledDirection_norm_le {n : ℕ} {e : Transverse n} (he : ‖e‖ = 1)
    (P : ℝ) (i : Option (Fin n)) : ‖coupledDirection e P i‖ ≤ 3 := by
  have ha : ‖(spatialAxis i : PhysicalSpace n).1‖ ≤ 1 := by
    cases i <;> simp [spatialAxis, PiLp.norm_single]
  have hz : ‖(spatialAxis i : PhysicalSpace n).2‖ ≤ 1 := by cases i <;> simp [spatialAxis]
  have hb : ‖(reflectedAxis e P i).1‖ ≤ 3 := by
    rw [reflectedAxis_horizontal]
    calc ‖(spatialAxis i).1 - radialStep e P i • e‖ ≤ ‖(spatialAxis i).1‖ + ‖radialStep e P i • e‖ :=
          norm_sub_le _ _
      _ ≤ 3 := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]; linarith [abs_radialStep_le_two he P i]
  change max (max ‖(spatialAxis i).1‖ ‖(reflectedAxis e P i).1‖) ‖(spatialAxis i).2‖ ≤ 3
  exact max_le (max_le (ha.trans (by norm_num)) hb) (hz.trans (by norm_num))

/-- The separation stays on the radial line. Only the ordinary second
derivative φ'' enters the coupled Laplacian. -/
theorem radial_line_eventually {n : ℕ} {p q e : Transverse n} {r P : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1) (heqp : q - p = r • e) (i : Option (Fin n)) :
    ∀ᶠ s : ℝ in 𝓝 0, ‖(q + s • (reflectedAxis e P i).1) -
        (p + s • (spatialAxis i).1)‖ = r - s * radialStep e P i := by
  have ht : ∀ᶠ s : ℝ in 𝓝 0, 0 < r - s * radialStep e P i :=
    (show Continuous (fun s : ℝ => r - s * radialStep e P i) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hr : 0 < r - 0 * radialStep e P i))
  filter_upwards [ht] with s hs
  have h : (q + s • (reflectedAxis e P i).1) - (p + s • (spatialAxis i).1) =
      (r - s * radialStep e P i) • e := by
    rw [reflectedAxis_horizontal, sub_smul, mul_smul, ← heqp]
    module
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hs, he, mul_one]

/-- The scalar second derivative along a straight line is the Hessian
evaluated twice on the direction. -/
theorem second_along_line_eq_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x v : E) (hF : ContDiffAt ℝ 2 F x) :
    iteratedDeriv 2 (fun s : ℝ => F (x + s • v)) 0 = fderiv ℝ (fderiv ℝ F) x v v := by
  let path : ℝ → E := fun s => x + s • v
  have hx : path 0 = x := by simp [path]
  have hp (s : ℝ) : HasDerivAt path v s := by
    simpa [path] using (((hasDerivAt_id s).smul_const v).const_add x)
  have hd : deriv path = fun _ => v := funext (fun s => (hp s).deriv)
  have h2 : iteratedDeriv 2 path 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hd]
    simp
  have hc : ContDiff ℝ 2 path := by dsimp [path]; fun_prop
  have hf : ContDiffAt ℝ 2 F (path 0) := by simpa only [hx] using hF
  change iteratedDeriv 2 (F ∘ path) 0 = _
  rw [iteratedDeriv_vcomp_two hf hc.contDiffAt, hx, hd, h2, iteratedFDeriv_two_apply]
  simp

theorem coordinateLaplacian_eq_sum_directional {n : ℕ} {F : PhysicalSpace n → ℝ}
    {x : PhysicalSpace n} (hF : ContDiffAt ℝ 2 F x) :
    coordinateLaplacian F x = ∑ i : Option (Fin n),
      iteratedDeriv 2 (fun s : ℝ => F (x + s • spatialAxis i)) 0 := by
  unfold coordinateLaplacian
  exact Finset.sum_congr rfl (fun i _ => (second_along_line_eq_hessian F x (spatialAxis i) hF).symm)

private def upperPath {n : ℕ} (φ : ℝ → ℝ) (r β : ℝ) (q v : Transverse n) (z a : ℝ)
    (s : ℝ) : PhysicalSpace n :=
  (q + s • v, z + s * a + φ (r - s * β))

private theorem affineRadial_hasDeriv (r β s : ℝ) :
    HasDerivAt (fun v : ℝ => r - v * β) (-β) s := by
  simpa only [one_mul] using (((hasDerivAt_id' s).mul_const β).const_sub r)

private theorem upperPath_hasDeriv {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (r β : ℝ) (q v : Transverse n) (z a s : ℝ) :
    HasDerivAt (upperPath φ r β q v z a)
      (v, a + deriv φ (r - s * β) * (-β)) s := by
  have h₁ := ((hasDerivAt_id s).smul_const v).const_add q
  have h₂ := ((hasDerivAt_id s).mul_const a).const_add z
  have h₃ := ((hφ.differentiable (by norm_num) (r-s*β)).hasDerivAt).comp s
    (affineRadial_hasDeriv r β s)
  change HasDerivAt (fun w : ℝ => (q + w • v, z + w * a + φ (r - w * β))) _ s
  simpa [Function.comp_def] using h₁.prodMk (h₂.add h₃)

private theorem upperPath_acceleration {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (r β : ℝ) (q v : Transverse n) (z a : ℝ) :
    iteratedDeriv 2 (upperPath φ r β q v z a) 0 =
      (0, β ^ 2 * iteratedDeriv 2 φ r) := by
  have hp := funext fun s => (upperPath_hasDeriv hφ r β q v z a s).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hp,
      iteratedDeriv_succ', iteratedDeriv_one]
  have hc' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hd : Differentiable ℝ (deriv φ) := hc'.differentiable one_ne_zero
  have h := ((hd (r - 0 * β)).hasDerivAt.comp (0 : ℝ) (affineRadial_hasDeriv r β 0)).mul_const (-β)
  have hp' := (hasDerivAt_const (0 : ℝ) v).prodMk (h.const_add a)
  convert hp'.deriv using 1 <;> simp
  ring

/-- W(t,p,q,z) at a fixed time. -/
def twoPointSlice {n : ℕ} (F : PhysicalSpace n → ℝ) (φ : ℝ → ℝ) (x : TwoPointSpace n) : ℝ :=
  F (x.1.2, x.2 + φ ‖x.1.2 - x.1.1‖) - F (x.1.1, x.2)

/-- Smoothness of the spatial two-point slice away from its diagonal. -/
theorem twoPointSlice_contDiffAt {n : ℕ} {F : PhysicalSpace n → ℝ} (hF : ContDiff ℝ 2 F)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {x : TwoPointSpace n} (hr : 0 < ‖x.1.2 - x.1.1‖) :
    ContDiffAt ℝ 2 (twoPointSlice F φ) x := by
  have hd : ContDiffAt ℝ 2 (fun y : TwoPointSpace n => y.1.2 - y.1.1) x := by fun_prop
  have hn := hd.norm ℝ (norm_pos_iff.mp hr)
  unfold twoPointSlice
  fun_prop

/-- Sharp spatial direction associated to an off-diagonal pair. -/
def radialUnit {n : ℕ} (p q : Transverse n) : Transverse n := ‖q - p‖⁻¹ • (q - p)

theorem radialUnit_properties {n : ℕ} {p q : Transverse n} (h : 0 < ‖q - p‖) :
    ‖radialUnit p q‖ = 1 ∧ q - p = ‖q - p‖ • radialUnit p q := by
  constructor
  · rw [radialUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
      inv_mul_cancel₀ h.ne']
  · rw [radialUnit, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

private theorem coupled_second_along_axis {n : ℕ} {F : PhysicalSpace n → ℝ}
    (hF : ContDiff ℝ 2 F) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {p q e : Transverse n} {z r : ℝ} (hr : 0 < r) (he : ‖e‖ = 1) (heqp : q-p = r • e)
    (i : Option (Fin n)) :
    let P := deriv φ r
    let a := spatialAxis i
    let b := reflectedAxis e P i
    let β := radialStep e P i
    let upper : PhysicalSpace n := (q, z + φ r)
    iteratedDeriv 2 (fun s : ℝ => twoPointSlice F φ (((p,q),z) + s • coupledDirection e P i)) 0 =
      fderiv ℝ (fderiv ℝ F) upper b b
        + β ^ 2 * iteratedDeriv 2 φ r * fderiv ℝ F upper (0,1)
        - fderiv ℝ (fderiv ℝ F) (p,z) a a := by
  dsimp only
  let P := deriv φ r
  let a : PhysicalSpace n := spatialAxis i
  let b := reflectedAxis e P i
  let β := radialStep e P i
  let upper : PhysicalSpace n := (q, z + φ r)
  let path := upperPath φ r β q b.1 z a.2
  have hpath : ContDiff ℝ 2 path := by
    change ContDiff ℝ 2 (fun s : ℝ => (q + s • b.1, z + s * a.2 + φ (r - s * β)))
    fun_prop
  have h0 : path 0 = upper := by simp [path,upperPath,upper]
  have h1 : deriv path 0 = b := by
    rw [show deriv path 0 = _ from (upperPath_hasDeriv hφ r β q b.1 z a.2 0).deriv]
    apply Prod.ext
    · rfl
    · dsimp [a,b,β,P]
      rw [reflectedAxis_vertical]
      simp only [zero_mul, sub_zero]
      ring
  have h2 := upperPath_acceleration hφ r β q b.1 z a.2
  have hnear : (fun s : ℝ => twoPointSlice F φ (((p,q),z) + s • coupledDirection e P i)) =ᶠ[𝓝 0]
      (fun s : ℝ => F (path s) - F ((p,z) + s • a)) := by
    filter_upwards [radial_line_eventually (P := P) hr he heqp i] with s hs
    change F (q + s • (reflectedAxis e P i).1, z + s * (spatialAxis i : PhysicalSpace n).2 +
       φ ‖q + s • (reflectedAxis e P i).1 - (p + s • (spatialAxis i).1)‖) - _ = _
    rw [hs]
    rfl
  have hu : ContDiffAt ℝ 2 (fun s => F (path s)) 0 := (hF.comp hpath).contDiffAt
  have hl : ContDiffAt ℝ 2 (fun s : ℝ => F ((p,z) + s • a)) 0 := by fun_prop
  have hupper : iteratedDeriv 2 (fun s => F (path s)) 0 =
      fderiv ℝ (fderiv ℝ F) upper b b + β ^ 2 * iteratedDeriv 2 φ r * fderiv ℝ F upper (0,1) := by
    change iteratedDeriv 2 (F ∘ path) 0 = _
    rw [iteratedDeriv_vcomp_two hF.contDiffAt hpath.contDiffAt, h0, h1, h2, iteratedFDeriv_two_apply]
    have hs : ((0, β ^ 2 * iteratedDeriv 2 φ r) : PhysicalSpace n) =
        (β ^ 2 * iteratedDeriv 2 φ r) • (0, 1) := by simp
    rw [hs, map_smul, smul_eq_mul]
  rw [hnear.iteratedDeriv_eq 2, iteratedDeriv_fun_sub hu hl, hupper,
      second_along_line_eq_hessian F (p,z) a hF.contDiffAt]

/-- The exact coupled spatial trace. All transverse components of the
distance Hessian cancel; its radial coefficient is 4/(1+φ'²). -/
theorem coupled_trace {n : ℕ} {F : PhysicalSpace n → ℝ} (hF : ContDiff ℝ 2 F)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p q e : Transverse n} {z r : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1) (heqp : q-p = r • e) :
    ∑ i : Option (Fin n), iteratedDeriv 2 (fun s : ℝ =>
      twoPointSlice F φ (((p,q),z) + s • coupledDirection e (deriv φ r) i)) 0 =
      coordinateLaplacian F (q, z+φ r) - coordinateLaplacian F (p,z) +
        (4 / (1 + (deriv φ r) ^ 2)) * iteratedDeriv 2 φ r * fderiv ℝ F (q,z+φ r) (0,1) := by
  have hs (i : Option (Fin n)) := coupled_second_along_axis (z := z) hF hφ hr he heqp i
  simp only at hs
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    radialStep_sq_sum he, sum_reflectedAxis he]
  unfold coordinateLaplacian
  ring

end HYM080
