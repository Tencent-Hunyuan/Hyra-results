module

public import HYM034.Foundation.Proofs.Coordinates

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace HYM034.Foundation
namespace Construction

def AboveAxis (A : Set Plane) : Prop := ∀ x ∈ A, 0 < x.2

def rayChart (a : ℝ) (x : Plane) : Plane := (a + x.1 * x.2, x.2)

def shear (c : ℝ → ℝ) (x : Plane) : Plane := (x.1, x.2 + c x.1)

def sectionIntegral (A : Set Plane) (s : ℝ) : ℝ :=
  ∫ q : ℝ, A.indicator (fun _ => (1 : ℝ)) (s, q)

theorem rayChart_above {A : Set Plane} (hA : AboveAxis A) (a : ℝ) :
    AboveAxis (rayChart a '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hA x hx

theorem rayChart_mem_iff {A : Set Plane} (hA : AboveAxis A)
    (a s q : ℝ) : rayChart a (s, q) ∈ rayChart a '' A ↔ (s, q) ∈ A := by
  constructor
  · rintro ⟨⟨s', q'⟩, hx, heq⟩
    have hq : q' = q := congrArg Prod.snd heq
    have hs : a + s' * q' = a + s * q := congrArg Prod.fst heq
    have hp := hA (s', q') hx
    dsimp at hp
    subst q'
    have hss : s' = s := (mul_right_cancel₀ (ne_of_gt hp)) (add_left_cancel hs)
    simpa [hss] using hx
  · exact fun hx => ⟨(s, q), hx, rfl⟩

theorem indicator_rayChart {A : Set Plane} (hA : AboveAxis A)
    (a s q : ℝ) :
    (rayChart a '' A).indicator (fun _ => (1 : ℝ)) (rayChart a (s, q)) =
      A.indicator (fun _ => (1 : ℝ)) (s, q) := by
  classical
  simp only [Set.indicator_apply, rayChart_mem_iff hA]

theorem ray_parameterization (a : ℝ) (u : Plane) (hu : u.2 ≠ 0) (t : ℝ) :
    (a, 0) + t • u = rayChart a (u.1 / u.2, t * u.2) := by
  ext <;> simp [rayChart]
  field_simp

theorem directedXRay_eq_lineIntegral {K : Set Plane} (hK : AboveAxis K)
    (a : ℝ) (u : Plane) (hu : 0 < u.2) :
    directedXRay K (a, 0) u =
      ∫ t : ℝ, K.indicator (fun _ => (1 : ℝ)) ((a, 0) + t • u) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply Set.indicator_of_notMem
  intro hm
  have hpos := hK _ hm
  have hneg : t < 0 := lt_of_not_ge ht
  have : t * u.2 < 0 := mul_neg_of_neg_of_pos hneg hu
  have hpos' : 0 < t * u.2 := by simpa using hpos
  linarith

theorem directedXRay_eq_zero_of_nonpos {K : Set Plane} (hK : AboveAxis K)
    (a : ℝ) (u : Plane) (hu : u.2 ≤ 0) : directedXRay K (a, 0) u = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  apply Set.indicator_of_notMem
  intro hm
  have hpos := hK _ hm
  have : t * u.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hu
  have hpos' : 0 < t * u.2 := by simpa using hpos
  linarith

/-- The exact change of variables behind (1.1) and (1.2). -/
theorem directedXRay_rayChart {A : Set Plane} (hA : AboveAxis A)
    (a : ℝ) (u : Plane) (hu : 0 < u.2) :
    directedXRay (rayChart a '' A) (a, 0) u =
      u.2⁻¹ * sectionIntegral A (u.1 / u.2) := by
  rw [directedXRay_eq_lineIntegral (rayChart_above hA a) a u hu]
  calc
    (∫ t : ℝ, (rayChart a '' A).indicator (fun _ => (1 : ℝ)) ((a, 0) + t • u)) =
        ∫ t : ℝ, A.indicator (fun _ => (1 : ℝ)) (u.1 / u.2, t * u.2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [ray_parameterization a u hu.ne' t, indicator_rayChart hA]
    _ = u.2⁻¹ * sectionIntegral A (u.1 / u.2) := by
      simpa [sectionIntegral, abs_of_pos (inv_pos.mpr hu), smul_eq_mul] using
        Measure.integral_comp_mul_right
          (fun q : ℝ => A.indicator (fun _ => (1 : ℝ)) (u.1 / u.2, q)) u.2

theorem shear_mem_iff (A : Set Plane) (c : ℝ → ℝ) (s q : ℝ) :
    (s, q) ∈ shear c '' A ↔ (s, q - c s) ∈ A := by
  constructor
  · rintro ⟨⟨s', q'⟩, hx, heq⟩
    have hs : s' = s := congrArg Prod.fst heq
    have hq : q' + c s' = q := congrArg Prod.snd heq
    subst s'
    have : q' = q - c s := by linarith
    simpa [this] using hx
  · intro hx
    refine ⟨(s, q - c s), hx, ?_⟩
    ext <;> simp [shear]

theorem sectionIntegral_shear (A : Set Plane) (c : ℝ → ℝ) (s : ℝ) :
    sectionIntegral (shear c '' A) s = sectionIntegral A s := by
  classical
  unfold sectionIntegral
  simp only [Set.indicator_apply, shear_mem_iff]
  exact integral_sub_right_eq_self
    (fun q : ℝ => if (s, q) ∈ A then (1 : ℝ) else 0) (c s) (μ := volume)

/-- A one-source shear preserves every directed X-ray, provided both sets
stay on the positive side of the source line. -/
theorem rayChart_shear_sameXRay {A : Set Plane} (c : ℝ → ℝ)
    (hA : AboveAxis A) (hB : AboveAxis (shear c '' A)) (a : ℝ) :
    SameDirectedXRay (rayChart a '' A) (rayChart a '' (shear c '' A)) (a, 0) := by
  intro u _
  by_cases hu : 0 < u.2
  · rw [directedXRay_rayChart hA a u hu, directedXRay_rayChart hB a u hu,
      sectionIntegral_shear]
  · have hu' := le_of_not_gt hu
    rw [directedXRay_eq_zero_of_nonpos (rayChart_above hA a) a u hu',
      directedXRay_eq_zero_of_nonpos (rayChart_above hB a) a u hu']

theorem psi_eq_rayChart_zero : psi = rayChart 0 := by
  funext x
  simp [psi, rayChart]

theorem V_eq_shear : V = shear (fun s => -s) := by
  funext x
  simp [V, shear, sub_eq_add_neg]

theorem W_eq_shear : W = shear (fun s => (s + 1) / 2) := rfl

theorem V_sameXRay {A : Set Plane} (hA : AboveAxis A) (hV : AboveAxis (V '' A)) :
    SameDirectedXRay (psi '' A) (psi '' (V '' A)) p₁ := by
  rw [psi_eq_rayChart_zero, V_eq_shear] at *
  exact rayChart_shear_sameXRay _ hA hV 0

theorem rayChart_sourceChart (x : Plane) (hx : x.2 ≠ 0) :
    rayChart 1 (sourceChart x) = psi x := by
  ext <;> simp [rayChart, sourceChart, psi]
  field_simp
  ring

theorem psi_image_eq_rayChart {A : Set Plane} (hA : AboveAxis A) :
    psi '' A = rayChart 1 '' (sourceChart '' A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨sourceChart x, ⟨x, hx, rfl⟩, rayChart_sourceChart x (hA x hx).ne'⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (rayChart_sourceChart x (hA x hx).ne').symm⟩

theorem sourceChart_above {A : Set Plane} (hA : AboveAxis A) :
    AboveAxis (sourceChart '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hA x hx

theorem sourceChart_H_image (A : Set Plane) :
    sourceChart '' (H '' A) = W '' (sourceChart '' A) := by
  simp [H, Set.image_image]

theorem H_sameXRay {A : Set Plane} (hA : AboveAxis A) (hH : AboveAxis (H '' A)) :
    SameDirectedXRay (psi '' A) (psi '' (H '' A)) p₂ := by
  have hW : AboveAxis (W '' (sourceChart '' A)) := by
    rw [← sourceChart_H_image]
    exact sourceChart_above hH
  rw [psi_image_eq_rayChart hA, psi_image_eq_rayChart hH, sourceChart_H_image]
  rw [W_eq_shear] at *
  exact rayChart_shear_sameXRay _ (sourceChart_above hA) hW 1

theorem psi_above {A : Set Plane} (hA : AboveAxis A) : AboveAxis (psi '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hA x hx

theorem psiInv_image_psi {A : Set Plane} (hA : AboveAxis A) :
    psiInv '' (psi '' A) = A := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa [psiInv_psi x (hA x hx).ne'] using hx
  · intro x hx
    exact ⟨psi x, ⟨x, hx, rfl⟩, psiInv_psi x (hA x hx).ne'⟩

end Construction
end HYM034.Foundation
