module

public import HYM034.Foundation.Proofs.Symplectic

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Explicit canonical maps associated with the four cubic monomial Hamiltonians.
The two rational maps are used only where their denominators are nonzero. -/
def cubicXFlow (a : ℝ) (z : Plane) : Plane := (z.1, z.2 - 3 * a * z.1 ^ 2)
def cubicXXYFlow (b : ℝ) (z : Plane) : Plane :=
  (z.1 / (1 - b * z.1), z.2 * (1 - b * z.1) ^ 2)
def cubicXYYFlow (c : ℝ) (z : Plane) : Plane :=
  (z.1 * (1 + c * z.2) ^ 2, z.2 / (1 + c * z.2))
def cubicYFlow (d : ℝ) (z : Plane) : Plane := (z.1 + 3 * d * z.2 ^ 2, z.2)

def dCubicXFlow (a : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  fstL.prod (sndL - (6 * a * z.1) • fstL)
def dCubicXXYFlow (b : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  (((1 - b * z.1) ^ 2)⁻¹ • fstL).prod
    ((-2 * b * z.2 * (1 - b * z.1)) • fstL + (1 - b * z.1) ^ 2 • sndL)
def dCubicXYYFlow (c : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  ((1 + c * z.2) ^ 2 • fstL + (2 * c * z.1 * (1 + c * z.2)) • sndL).prod
    (((1 + c * z.2) ^ 2)⁻¹ • sndL)
def dCubicYFlow (d : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  (fstL + (6 * d * z.2) • sndL).prod sndL

theorem hasFDerivAt_cubicXFlow (a : ℝ) (z : Plane) :
    HasFDerivAt (cubicXFlow a) (dCubicXFlow a z) z := by
  have hx : HasFDerivAt (fun x : Plane => x.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun x : Plane => x.2) sndL z := hasFDerivAt_snd
  convert hx.prodMk (hy.sub ((hx.pow 2).const_mul (3 * a))) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [dCubicXFlow, smul_eq_mul]
    ring

theorem hasFDerivAt_cubicXXYFlow (b : ℝ) (z : Plane) (hz : 1 - b * z.1 ≠ 0) :
    HasFDerivAt (cubicXXYFlow b) (dCubicXXYFlow b z) z := by
  have hx : HasFDerivAt (fun x : Plane => x.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun x : Plane => x.2) sndL z := hasFDerivAt_snd
  have ht := (hx.const_mul b).const_sub 1
  have hi := (hasDerivAt_inv hz).comp_hasFDerivAt z ht
  convert (hx.mul hi).prodMk (hy.mul (ht.pow 2)) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    all_goals simp [dCubicXXYFlow, smul_eq_mul]
    · field_simp
      ring
    · ring

theorem hasFDerivAt_cubicXYYFlow (c : ℝ) (z : Plane) (hz : 1 + c * z.2 ≠ 0) :
    HasFDerivAt (cubicXYYFlow c) (dCubicXYYFlow c z) z := by
  have hx : HasFDerivAt (fun x : Plane => x.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun x : Plane => x.2) sndL z := hasFDerivAt_snd
  have ht := (hy.const_mul c).const_add 1
  have hi := (hasDerivAt_inv hz).comp_hasFDerivAt z ht
  convert (hx.mul (ht.pow 2)).prodMk (hy.mul hi) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    all_goals simp [dCubicXYYFlow, smul_eq_mul]
    · ring
    · field_simp
      ring

theorem hasFDerivAt_cubicYFlow (d : ℝ) (z : Plane) :
    HasFDerivAt (cubicYFlow d) (dCubicYFlow d z) z := by
  have hx : HasFDerivAt (fun x : Plane => x.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun x : Plane => x.2) sndL z := hasFDerivAt_snd
  convert (hx.add ((hy.pow 2).const_mul (3 * d))).prodMk hy using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [dCubicYFlow, smul_eq_mul]
    ring

theorem preservesAreaForm_dCubicXFlow (a : ℝ) (z : Plane) :
    PreservesAreaForm (dCubicXFlow a z) := by
  intro v w
  simp [areaForm, dCubicXFlow, fstL, sndL]
  ring

theorem preservesAreaForm_dCubicXXYFlow (b : ℝ) (z : Plane)
    (hz : 1 - b * z.1 ≠ 0) : PreservesAreaForm (dCubicXXYFlow b z) := by
  intro v w
  simp [areaForm, dCubicXXYFlow, fstL, sndL]
  field_simp
  ring

theorem preservesAreaForm_dCubicXYYFlow (c : ℝ) (z : Plane)
    (hz : 1 + c * z.2 ≠ 0) : PreservesAreaForm (dCubicXYYFlow c z) := by
  intro v w
  simp [areaForm, dCubicXYYFlow, fstL, sndL]
  field_simp
  ring

theorem preservesAreaForm_dCubicYFlow (d : ℝ) (z : Plane) :
    PreservesAreaForm (dCubicYFlow d z) := by
  intro v w
  simp [areaForm, dCubicYFlow, fstL, sndL]
  ring

@[simp] theorem cubicXFlow_zero (a : ℝ) : cubicXFlow a 0 = 0 := by
  simp [cubicXFlow]
@[simp] theorem cubicXXYFlow_zero (b : ℝ) : cubicXXYFlow b 0 = 0 := by
  simp [cubicXXYFlow]
@[simp] theorem cubicXYYFlow_zero (c : ℝ) : cubicXYYFlow c 0 = 0 := by
  simp [cubicXYYFlow]
@[simp] theorem cubicYFlow_zero (d : ℝ) : cubicYFlow d 0 = 0 := by
  simp [cubicYFlow]

@[fun_prop] theorem analyticAt_cubicXFlow (a : ℝ) (z : Plane) :
    AnalyticAt ℝ (cubicXFlow a) z := by unfold cubicXFlow; fun_prop
@[fun_prop] theorem analyticAt_cubicXXYFlow (b : ℝ) (z : Plane)
    (hz : 1 - b * z.1 ≠ 0) : AnalyticAt ℝ (cubicXXYFlow b) z := by
  unfold cubicXXYFlow
  fun_prop (disch := assumption)
@[fun_prop] theorem analyticAt_cubicXYYFlow (c : ℝ) (z : Plane)
    (hz : 1 + c * z.2 ≠ 0) : AnalyticAt ℝ (cubicXYYFlow c) z := by
  unfold cubicXYYFlow
  fun_prop (disch := assumption)
@[fun_prop] theorem analyticAt_cubicYFlow (d : ℝ) (z : Plane) :
    AnalyticAt ℝ (cubicYFlow d) z := by unfold cubicYFlow; fun_prop

theorem cubicXFlow_inverse (a : ℝ) (z : Plane) :
    cubicXFlow (-a) (cubicXFlow a z) = z := by
  apply Prod.ext <;> simp [cubicXFlow]

theorem cubicXXYFlow_inverse (b : ℝ) (z : Plane) (hz : 1 - b * z.1 ≠ 0) :
    cubicXXYFlow (-b) (cubicXXYFlow b z) = z := by
  have ht : 1 - (-b) * (z.1 / (1 - b * z.1)) = (1 - b * z.1)⁻¹ := by
    field_simp
    ring
  apply Prod.ext
  all_goals simp only [cubicXXYFlow, ht]
  all_goals field_simp [hz, show 1 - z.1 * b ≠ 0 by simpa [mul_comm] using hz]

theorem cubicXYYFlow_inverse (c : ℝ) (z : Plane) (hz : 1 + c * z.2 ≠ 0) :
    cubicXYYFlow (-c) (cubicXYYFlow c z) = z := by
  have ht : 1 + (-c) * (z.2 / (1 + c * z.2)) = (1 + c * z.2)⁻¹ := by
    field_simp
    ring
  apply Prod.ext
  all_goals simp only [cubicXYYFlow, ht]
  all_goals field_simp [hz, show 1 + z.2 * c ≠ 0 by simpa [mul_comm] using hz]

theorem cubicYFlow_inverse (d : ℝ) (z : Plane) :
    cubicYFlow (-d) (cubicYFlow d z) = z := by
  apply Prod.ext <;> simp [cubicYFlow]

/-- A concrete analytic symplectic germ, assembled from exact monomial maps. -/
def cubicCanonical (a b c d : ℝ) (z : Plane) : Plane :=
  cubicYFlow d (cubicXYYFlow c (cubicXXYFlow b (cubicXFlow a z)))

def cubicCanonicalInv (a b c d : ℝ) (z : Plane) : Plane :=
  cubicXFlow (-a) (cubicXXYFlow (-b) (cubicXYYFlow (-c) (cubicYFlow (-d) z)))

@[simp] theorem cubicCanonical_zero (a b c d : ℝ) : cubicCanonical a b c d 0 = 0 := by
  simp [cubicCanonical]

@[simp] theorem cubicCanonicalInv_zero (a b c d : ℝ) : cubicCanonicalInv a b c d 0 = 0 := by
  simp [cubicCanonicalInv]

theorem analyticAt_cubicCanonical (a b c d : ℝ) (z : Plane)
    (hB : 1 - b * (cubicXFlow a z).1 ≠ 0)
    (hC : 1 + c * (cubicXXYFlow b (cubicXFlow a z)).2 ≠ 0) :
    AnalyticAt ℝ (cubicCanonical a b c d) z := by
  have h₁ : AnalyticAt ℝ (fun x => cubicXXYFlow b (cubicXFlow a x)) z :=
    (analyticAt_cubicXXYFlow b _ hB).comp (analyticAt_cubicXFlow a z)
  have h₂ : AnalyticAt ℝ
      (fun x => cubicXYYFlow c (cubicXXYFlow b (cubicXFlow a x))) z :=
    (analyticAt_cubicXYYFlow c _ hC).comp
      (f := fun x => cubicXXYFlow b (cubicXFlow a x)) (x := z) h₁
  exact (analyticAt_cubicYFlow d _).comp
    (f := fun x => cubicXYYFlow c (cubicXXYFlow b (cubicXFlow a x))) (x := z) h₂

theorem analyticAt_cubicCanonical_zero (a b c d : ℝ) :
    AnalyticAt ℝ (cubicCanonical a b c d) 0 :=
  analyticAt_cubicCanonical a b c d 0 (by simp) (by simp)

theorem analyticAt_cubicCanonicalInv_zero (a b c d : ℝ) :
    AnalyticAt ℝ (cubicCanonicalInv a b c d) 0 := by
  exact (analyticAt_cubicXFlow (-a) _).comp
    ((analyticAt_cubicXXYFlow (-b) _ (by simp)).comp
      ((analyticAt_cubicXYYFlow (-c) _ (by simp)).comp (analyticAt_cubicYFlow (-d) 0)))

def dCubicCanonical (a b c d : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  (dCubicYFlow d (cubicXYYFlow c (cubicXXYFlow b (cubicXFlow a z)))).comp
    ((dCubicXYYFlow c (cubicXXYFlow b (cubicXFlow a z))).comp
      ((dCubicXXYFlow b (cubicXFlow a z)).comp (dCubicXFlow a z)))

theorem hasFDerivAt_cubicCanonical (a b c d : ℝ) (z : Plane)
    (hB : 1 - b * (cubicXFlow a z).1 ≠ 0)
    (hC : 1 + c * (cubicXXYFlow b (cubicXFlow a z)).2 ≠ 0) :
    HasFDerivAt (cubicCanonical a b c d) (dCubicCanonical a b c d z) z := by
  have h₁ := (hasFDerivAt_cubicXXYFlow b _ hB).comp z (hasFDerivAt_cubicXFlow a z)
  have h₂ := (hasFDerivAt_cubicXYYFlow c _ hC).comp
    (f := fun x => cubicXXYFlow b (cubicXFlow a x)) z h₁
  exact (hasFDerivAt_cubicYFlow d _).comp
    (f := fun x => cubicXYYFlow c (cubicXXYFlow b (cubicXFlow a x))) z h₂

theorem dCubicCanonical_zero (a b c d : ℝ) :
    dCubicCanonical a b c d 0 = ContinuousLinearMap.id ℝ Plane := by
  apply ContinuousLinearMap.ext
  intro v
  simp [dCubicCanonical, dCubicXFlow, dCubicXXYFlow, dCubicXYYFlow,
    dCubicYFlow, fstL, sndL]

theorem hasFDerivAt_cubicCanonical_zero (a b c d : ℝ) :
    HasFDerivAt (cubicCanonical a b c d) (ContinuousLinearMap.id ℝ Plane) 0 := by
  simpa only [dCubicCanonical_zero] using
    hasFDerivAt_cubicCanonical a b c d 0 (by simp) (by simp)

theorem fderiv_cubicCanonical_preservesAreaForm (a b c d : ℝ) (z : Plane)
    (hB : 1 - b * (cubicXFlow a z).1 ≠ 0)
    (hC : 1 + c * (cubicXXYFlow b (cubicXFlow a z)).2 ≠ 0) :
    PreservesAreaForm (fderiv ℝ (cubicCanonical a b c d) z) := by
  rw [(hasFDerivAt_cubicCanonical a b c d z hB hC).fderiv]
  exact (preservesAreaForm_dCubicYFlow d _).comp
    ((preservesAreaForm_dCubicXYYFlow c _ hC).comp
      ((preservesAreaForm_dCubicXXYFlow b _ hB).comp (preservesAreaForm_dCubicXFlow a z)))

theorem cubicCanonicalInv_cubicCanonical (a b c d : ℝ) (z : Plane)
    (hB : 1 - b * (cubicXFlow a z).1 ≠ 0)
    (hC : 1 + c * (cubicXXYFlow b (cubicXFlow a z)).2 ≠ 0) :
    cubicCanonicalInv a b c d (cubicCanonical a b c d z) = z := by
  unfold cubicCanonicalInv cubicCanonical
  rw [cubicYFlow_inverse, cubicXYYFlow_inverse c _ hC,
    cubicXXYFlow_inverse b _ hB, cubicXFlow_inverse]

theorem cubicCanonical_cubicCanonicalInv (a b c d : ℝ) (z : Plane)
    (hC : 1 + (-c) * (cubicYFlow (-d) z).2 ≠ 0)
    (hB : 1 - (-b) * (cubicXYYFlow (-c) (cubicYFlow (-d) z)).1 ≠ 0) :
    cubicCanonical a b c d (cubicCanonicalInv a b c d z) = z := by
  unfold cubicCanonicalInv cubicCanonical
  have hX (v : Plane) : cubicXFlow a (cubicXFlow (-a) v) = v := by
    simpa only [neg_neg] using cubicXFlow_inverse (-a) v
  have hY (v : Plane) : cubicYFlow d (cubicYFlow (-d) v) = v := by
    simpa only [neg_neg] using cubicYFlow_inverse (-d) v
  have hXYY : cubicXYYFlow c (cubicXYYFlow (-c) (cubicYFlow (-d) z)) =
      cubicYFlow (-d) z := by
    simpa only [neg_neg] using cubicXYYFlow_inverse (-c) _ hC
  have hXXY : cubicXXYFlow b
      (cubicXXYFlow (-b) (cubicXYYFlow (-c) (cubicYFlow (-d) z))) =
      cubicXYYFlow (-c) (cubicYFlow (-d) z) := by
    simpa only [neg_neg] using cubicXXYFlow_inverse (-b) _ hB
  rw [hX, hXXY, hXYY, hY]


open Filter in
open scoped Topology in
theorem cubicCanonical_local_inverse (a b c d : ℝ) :
    (∀ᶠ z in 𝓝 (0 : Plane), cubicCanonicalInv a b c d (cubicCanonical a b c d z) = z) ∧
    (∀ᶠ z in 𝓝 (0 : Plane), cubicCanonical a b c d (cubicCanonicalInv a b c d z) = z) := by
  have hA := (analyticAt_cubicXFlow a (0 : Plane)).continuousAt
  have hBA : ContinuousAt (fun z => cubicXXYFlow b (cubicXFlow a z)) 0 :=
    ((analyticAt_cubicXXYFlow b _ (by simp)).comp (analyticAt_cubicXFlow a 0)).continuousAt
  have hD := (analyticAt_cubicYFlow (-d) (0 : Plane)).continuousAt
  have hCD : ContinuousAt (fun z => cubicXYYFlow (-c) (cubicYFlow (-d) z)) 0 :=
    ((analyticAt_cubicXYYFlow (-c) _ (by simp)).comp (analyticAt_cubicYFlow (-d) 0)).continuousAt
  have hcB : ContinuousAt (fun z => 1 - b * (cubicXFlow a z).1) 0 := by fun_prop
  have hcC : ContinuousAt (fun z => 1 + c * (cubicXXYFlow b (cubicXFlow a z)).2) 0 := by
    fun_prop
  have hcCi : ContinuousAt (fun z => 1 + (-c) * (cubicYFlow (-d) z).2) 0 := by fun_prop
  have hcBi : ContinuousAt
      (fun z => 1 - (-b) * (cubicXYYFlow (-c) (cubicYFlow (-d) z)).1) 0 := by fun_prop
  constructor
  · filter_upwards [hcB.eventually_ne (y := (0 : ℝ)) (by simp), hcC.eventually_ne (y := (0 : ℝ)) (by simp)] with z hB hC
    exact cubicCanonicalInv_cubicCanonical a b c d z hB hC
  · filter_upwards [hcCi.eventually_ne (y := (0 : ℝ)) (by simp), hcBi.eventually_ne (y := (0 : ℝ)) (by simp)] with z hC hB
    exact cubicCanonical_cubicCanonicalInv a b c d z hC hB

end HYM034.Foundation.Construction
