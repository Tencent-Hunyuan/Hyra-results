module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import HYM034.Lift
public import HYM034.Shears
public import HYM034.Foundation.Proofs.XRay

@[expose] public section

/-! Weighted ray data in the centered shear coordinates. On an upward ray
with slope s, the substitution q = t^α makes the data an ordinary section integral. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory HYM034.Foundation HYM034.Foundation.Construction
namespace HYM034.Weighted

def InChart (α : ℝ) (A : Set Plane) : Prop := ∀ x ∈ A, 0 < 1 + α * x.2

def rayMap (α a : ℝ) (x : Plane) : Plane :=
  (a + (x.1 - a) * height α x.2, height α x.2)

private theorem above_rayMap {α : ℝ} {A : Set Plane} (hA : InChart α A) (a : ℝ) :
    AboveAxis (rayMap α a '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  exact Real.rpow_pos_of_pos (hA x hx) _

private theorem rayMap_mem {α : ℝ} (hα : 0 < α) {A : Set Plane} (hA : InChart α A)
    (a s t : ℝ) (ht : 0 < t) :
    ((a,0) + t • (s,1) : Plane) ∈ rayMap α a '' A ↔
    (s + a, (t ^ α - 1) / α) ∈ A := by
  constructor
  · rintro ⟨x, hx, he⟩
    have hy : height α x.2 = t := by simpa [rayMap] using congrArg Prod.snd he
    have hr : x.2 = (t ^ α - 1) / α := by
      have hh := congrArg (fun z : ℝ => z ^ α) hy
      change ((1 + α * x.2) ^ α⁻¹) ^ α = t ^ α at hh
      rw [Real.rpow_inv_rpow (hA x hx).le hα.ne'] at hh
      apply (eq_div_iff hα.ne').mpr
      linarith
    have hs : a + (x.1 - a) * t = a + t * s := by
      simpa [rayMap, hy] using congrArg Prod.fst he
    have hx₁ : x.1 = s + a := by
      have e : x.1 - a = s := mul_right_cancel₀ ht.ne' (by linarith [mul_comm s t])
      linarith
    simpa only [← hx₁, ← hr, Prod.mk.eta] using hx
  · intro hx
    refine ⟨_, hx, ?_⟩
    have hy : height α ((t ^ α - 1) / α) = t := by
      unfold height
      rw [show 1 + α * ((t ^ α - 1) / α) = t ^ α by field_simp; ring]
      exact Real.rpow_rpow_inv ht.le hα.ne'
    ext <;> simp [rayMap, hy, mul_comm]

theorem chord_rayMap_up {α : ℝ} (hα : 0 < α) {A : Set Plane} (hA : InChart α A)
    (a s : ℝ) :
    chord α (rayMap α a '' A) (a,0) (s,1) = α * sectionIntegral A (s+a) := by
  classical
  let f := fun t : ℝ => (rayMap α a '' A).indicator (fun _ => (1 : ℝ))
    ((a,0) + t • (s,1)) * |t| ^ (α-1)
  let g := fun q : ℝ => A.indicator (fun _ => (1 : ℝ)) (s+a, (q-1)/α)
  have hf : ∫ t in Ioi (0 : ℝ), f t = ∫ t : ℝ, f t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hn : ((a,0) + t • (s,1) : Plane) ∉ rayMap α a '' A := by
      intro hm
      exact ht (by simpa using above_rayMap hA a _ hm)
    simp only [f, indicator_of_notMem hn, zero_mul]
  have hg : ∫ q in Ioi (0 : ℝ), g q = ∫ q : ℝ, g q := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hn : (s + a, (q-1)/α) ∉ A := by
      intro hm
      have h := hA _ hm
      change 0 < 1 + α * ((q-1)/α) at h
      exact hq (by rwa [show 1 + α * ((q-1)/α) = q by field_simp; ring] at h)
    exact indicator_of_notMem hn _
  change α * (∫ t : ℝ, f t) = _
  rw [← hf, ← integral_const_mul]
  calc
    (∫ t in Ioi 0, α * f t) = ∫ t in Ioi (0 : ℝ), (α * t ^ (α-1)) • g (t ^ α) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [f,g,abs_of_pos (mem_Ioi.mp ht), Set.indicator_apply, rayMap_mem hα hA a s t ht,
        smul_eq_mul]
      ring
    _ = ∫ q in Ioi (0 : ℝ), g q := MeasureTheory.integral_comp_rpow_Ioi_of_pos hα
    _ = ∫ q : ℝ, g q := hg
    _ = α * sectionIntegral A (s+a) := by
      let k := fun q : ℝ => A.indicator (fun _ => (1 : ℝ)) (s+a,q)
      calc
        _ = ∫ t : ℝ, k (t / α) := integral_sub_right_eq_self (fun t => k (t/α)) 1 (μ := volume)
        _ = _ := by simpa [smul_eq_mul, abs_of_pos hα, k, sectionIntegral] using Measure.integral_comp_div k α

theorem chord_direction_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (α : ℝ)
    (A : Set E) (p u : E) (c : ℝ) (hc : c ≠ 0) :
    chord α A p (c • u) = (|c| ^ (α-1))⁻¹ * |c|⁻¹ * chord α A p u := by
  let f := fun t : ℝ => A.indicator (fun _ => (1 : ℝ)) (p + t • u) * |t| ^ (α-1)
  have hn : |c| ^ (α-1) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  have he (t : ℝ) : A.indicator (fun _ => (1:ℝ)) (p + t • c • u) * |t| ^ (α-1) =
      (|c| ^ (α-1))⁻¹ * f (t*c) := by
    simp only [f, smul_smul, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg c)]
    field_simp
  unfold chord
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_right f c]
  simp only [smul_eq_mul, abs_inv]
  dsimp [f]
  ring

private theorem rayMap_shear_equal {α : ℝ} (hα : 0 < α) {A : Set Plane} (c : ℝ → ℝ)
    (hA : InChart α A) (hB : InChart α (yShear c '' A)) (a : ℝ) (u : Plane) :
    chord α (rayMap α a '' A) (a,0) u = chord α (rayMap α a '' (yShear c '' A)) (a,0) u := by
  by_cases hz : u.2 = 0
  · have vanish (K : Set Plane) (hK : AboveAxis K) : chord α K (a,0) u = 0 := by
      have hh (t : ℝ) : ((a,0) + t • u : Plane) ∉ K := by
        intro h
        have := hK _ h
        simp [hz] at this
      simp [chord, Set.indicator_of_notMem, hh]
    rw [vanish _ (above_rayMap hA a), vanish _ (above_rayMap hB a)]
  · have he : u = u.2 • (u.1/u.2, (1:ℝ)) := by
      ext <;> simp [hz, mul_div_cancel₀]
    set s := u.1/u.2
    calc
      _ = chord α (rayMap α a '' A) (a,0) (u.2 • (s,1)) := congrArg _ he
      _ = chord α (rayMap α a '' (yShear c '' A)) (a,0) (u.2 • (s,1)) := by
        rw [chord_direction_smul _ _ _ _ _ hz, chord_direction_smul _ _ _ _ _ hz,
          chord_rayMap_up hα hA, chord_rayMap_up hα hB]
        rw [show yShear c = shear c from rfl, sectionIntegral_shear]
      _ = _ := congrArg _ he.symm

private theorem physical_eq_second {α : ℝ} {A : Set Plane} (hA : InChart α A) :
    physical α '' A = rayMap α 1 '' (secondChart α '' A) := by
  rw [image_image]
  apply Set.image_congr
  intro x hx
  have h := hA x hx
  have hd : displacement α x.2 = 1 - (height α x.2)⁻¹ := by
    rw [displacement, height, Real.rpow_neg h.le]
  have hn : height α x.2 ≠ 0 := (Real.rpow_pos_of_pos h _).ne'
  ext <;> simp [physical, rayMap, secondChart, xShear, hd]
  field_simp
  ring

theorem both_source_data {α : ℝ} (hα : 0 < α) {A : Set Plane}
    (hA : InChart α A) (hB : InChart α (firstShear '' A)) (hinv : dynamics α '' A = A)
    (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) (u : Plane) :
    chord α (physical α '' A) (a,0) u = chord α (physical α '' (firstShear '' A)) (a,0) u := by
  rcases Set.mem_insert_iff.mp ha with rfl | h
  · have he : physical α = rayMap α 0 := by funext x; simp [physical,rayMap]
    rw [he]
    exact rayMap_shear_equal hα _ hA hB _ _
  · rw [Set.mem_singleton_iff.mp h, physical_eq_second hA, physical_eq_second hB]
    have he : secondChart α '' (firstShear '' A) = yShear (fun s : ℝ => s/2) '' (secondChart α '' A) := by
      rw [shears_eq_on_invariant α A hinv, image_image, image_image]
      apply Set.image_congr
      intro x _
      ext <;> simp [secondChart,secondChartInv,secondShear,xShear,yShear]
    have hc (S : Set Plane) (hS : InChart α S) : InChart α (secondChart α '' S) := by
      rintro _ ⟨x,hx,rfl⟩
      exact hS x hx
    have hfinal := hc _ hB
    rw [he] at hfinal ⊢
    exact rayMap_shear_equal hα _ (hc _ hA) hfinal _ _

end HYM034.Weighted
