module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import HYM034.Basic

@[expose] public section

/-! The planar construction gives equality in every direction at the two
standard sources. Conical lifting preserves that equality. An affine change
of coordinates then places the sources at any prescribed ordered pair. -/

noncomputable section
open Set MeasureTheory

namespace HYM034

def Body {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (A : Set E) : Prop := IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty

def StandardPlanarPair (α : ℝ) : Prop :=
  ∃ A B : Set HYM034.Foundation.Plane, Body A ∧ Body B ∧ A ≠ B ∧
    (∀ x ∈ A, 0 < x.2) ∧ (∀ x ∈ B, 0 < x.2) ∧
    ∀ a ∈ ({0, 1} : Set ℝ), ∀ u : HYM034.Foundation.Plane, chord α A (a, 0) u = chord α B (a, 0) u

theorem body_coneLift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {A : Set HYM034.Foundation.Plane} (hA : Body A) (above : ∀ x ∈ A, 0 < x.2) :
    Body (coneLift (F := F) A) := by
  obtain ⟨hc, hcv, hint⟩ := hA
  obtain ⟨M, hM⟩ := hc.bddAbove_image (f := Prod.snd) continuous_snd.continuousOn
  have hclosed : IsClosed (coneLift (F := F) A) :=
    (hc.isClosed.preimage continuous_fst).inter
      (isClosed_le (continuous_norm.comp continuous_snd) (continuous_snd.comp continuous_fst))
  refine ⟨(hc.prod (isCompact_closedBall (0 : F) M)).of_isClosed_subset hclosed ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨hz.1, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hz.2.trans (hM (mem_image_of_mem _ hz.1))
  · intro x hx y hy a b ha hb hab
    refine ⟨hcv hx.1 hy.1 ha hb hab, ?_⟩
    change ‖a • x.2 + b • y.2‖ ≤ a * x.1.2 + b * y.1.2
    calc
      _ ≤ ‖a • x.2‖ + ‖b • y.2‖ := norm_add_le _ _
      _ = a * ‖x.2‖ + b * ‖y.2‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg, ha, hb]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
  · obtain ⟨x, hx⟩ := hint
    let U : Set (HYM034.Foundation.Plane × F) := Prod.fst ⁻¹' interior A ∩ {z | ‖z.2‖ < z.1.2}
    have hopen : IsOpen U := (isOpen_interior.preimage continuous_fst).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) (continuous_snd.comp continuous_fst))
    have hsub : U ⊆ coneLift A := fun _ hz => ⟨interior_subset hz.1, hz.2.le⟩
    exact ⟨(x, 0), interior_maximal hsub hopen
      ⟨hx, by simpa using above x (interior_subset hx)⟩⟩

theorem coneLift_ne {F : Type*} [NormedAddCommGroup F] {A B : Set HYM034.Foundation.Plane}
    (hAB : A ≠ B) (hA : ∀ x ∈ A, 0 < x.2) (hB : ∀ x ∈ B, 0 < x.2) :
    coneLift (F := F) A ≠ coneLift B := by
  intro e
  apply hAB
  ext x
  have zero_mem (S : Set HYM034.Foundation.Plane) (hS : ∀ y ∈ S, 0 < y.2) :
      (x, (0 : F)) ∈ coneLift S ↔ x ∈ S :=
    ⟨And.left, fun hx => ⟨hx, by simpa using (hS x hx).le⟩⟩
  rw [← zero_mem A hA, e, zero_mem B hB]

private theorem equiv_mapping_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g : E ≃L[ℝ] E, g u = v := by
  let e := (LinearEquiv.coord ℝ E u hu).trans (LinearEquiv.toSpanNonzeroSingleton ℝ E v hv)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g.toContinuousLinearEquiv, ?_⟩
  have h := hg ⟨u, Submodule.mem_span_singleton_self u⟩
  simpa [e, LinearEquiv.coord_self, LinearEquiv.toSpanNonzeroSingleton_apply] using h.symm

private theorem affine_body {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) (b : G) {A : Set E} (hA : Body A) :
    Body ((fun x => b + e x) '' A) := by
  let h := e.toHomeomorph.trans (Homeomorph.addLeft b)
  refine ⟨hA.1.image h.continuous, ?_, ?_⟩
  · have hconv := (hA.2.1.linear_image e.toLinearEquiv.toLinearMap).translate b
    simpa [image_image] using hconv
  · change (interior (h '' A)).Nonempty
    rw [← h.image_interior]
    exact hA.2.2.image h

theorem chord_affine_image {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (α : ℝ) (e : E ≃L[ℝ] G)
    (b : G) (A : Set E) (p u : E) :
    chord α ((fun x => b + e x) '' A) (b + e p) (e u) = chord α A p u := by
  classical
  unfold chord
  apply congrArg (α * ·)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  have he : Function.Injective (fun x => b + e x) :=
    ((add_right_injective b)).comp e.injective
  have hm : b + e p + t • e u ∈ (fun x => b + e x) '' A ↔ p + t • u ∈ A := by
    rw [show b + e p + t • e u = b + e (p + t • u) by simp [add_assoc]]
    exact he.mem_set_image
  by_cases h : p + t • u ∈ A
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h]

/-- For a fixed order, the planar pair supplies compact, full-dimensional
counterexamples at every prescribed pair. Equality holds pointwise on the sphere. -/
theorem counterexamples_of_planar {α : ℝ} (hp : StandardPlanarPair α)
    (n : ℕ) (hn : 2 ≤ n) (p₁ p₂ : Space n) (hne : p₁ ≠ p₂) :
    ∃ K L : Set (Space n), Body K ∧ Body L ∧ K ≠ L ∧
      ∀ p ∈ ({p₁, p₂} : Set (Space n)), ∀ u : Space n, chord α K p u = chord α L p u := by
  obtain ⟨A, B, hA, hB, hAB, aboveA, aboveB, eqData⟩ := hp
  let F := Space (n - 2)
  let E := HYM034.Foundation.Plane × F
  let x : E := ((1, 0), 0)
  have hx : x ≠ 0 := by
    intro e
    have h := congrArg (fun z : E => z.1.1) e
    norm_num [x] at h
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Space n) := by
    simp [E, F, Space, HYM034.Foundation.Plane, Module.finrank_prod]
    omega
  let e₀ : E ≃L[ℝ] Space n := ContinuousLinearEquiv.ofFinrankEq hdim
  obtain ⟨g, hg⟩ := equiv_mapping_vector (show e₀ x ≠ 0 from fun he => hx (e₀.injective (he.trans (map_zero e₀).symm)))
    (sub_ne_zero.mpr hne.symm)
  let e := e₀.trans g
  have hs₁ : p₁ + e (0 : E) = p₁ := by simp
  have hs₂ : p₁ + e x = p₂ := by
    change p₁ + g (e₀ x) = p₂
    rw [hg]
    abel
  let push := fun (C : Set HYM034.Foundation.Plane) => (fun z : E => p₁ + e z) '' coneLift C
  refine ⟨push A, push B, affine_body e p₁ (body_coneLift hA aboveA),
    affine_body e p₁ (body_coneLift hB aboveB), ?_, ?_⟩
  · exact fun h => coneLift_ne (F := F) hAB aboveA aboveB
      ((Set.image_injective.mpr ((add_right_injective p₁).comp e.injective)) h)
  · have lift_eq (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) (u : E) :
        chord α (coneLift A) ((a,0), (0 : F)) u =
          chord α (coneLift B) ((a,0), (0 : F)) u := by
      obtain ⟨v,w⟩ := u
      rw [chord_cone_lift α a A aboveA, chord_cone_lift α a B aboveB, eqData a ha v]
    have eq_push (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) (u : Space n) :
        chord α (push A) (p₁ + e ((a,0), (0 : F))) u =
          chord α (push B) (p₁ + e ((a,0), (0 : F))) u := by
      obtain ⟨v,rfl⟩ := e.surjective u
      dsimp only [push]
      rw [chord_affine_image, chord_affine_image]
      exact lift_eq a ha v
    intro p hp' u
    rcases Set.mem_insert_iff.mp hp' with rfl | hp₂
    · rw [← hs₁]
      exact eq_push 0 (by simp) u
    · rw [Set.mem_singleton_iff.mp hp₂, ← hs₂]
      exact eq_push 1 (by simp) u

theorem hyProverTarget_of_planar (h : ∀ α : ℝ, 0 < α → StandardPlanarPair α) : HyProverTarget := by
  intro α hα n hn p q hpq
  obtain ⟨K, L, hK, hL, hne, eq⟩ := counterexamples_of_planar (h α hα) n hn p q hpq
  exact ⟨K, L, hK, hL, hne, fun x hx => Filter.Eventually.of_forall fun u => eq x hx u.1⟩

end HYM034
