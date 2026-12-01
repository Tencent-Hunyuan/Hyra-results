import HYM080.Statement
import Mathlib.Tactic.Linarith

/-! Supremum formulation of the two uniform limits. All suprema are real
least upper bounds; eventual boundedness is proved from the uniform estimates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

def levelSlopeValues {n : ℕ} (u : Field n) (s : Set ℝ) (t : ℝ) : Set ℝ :=
  {r | ∃ (p : Transverse n) (l : ℝ), l ∈ s ∧ r = ‖fderiv ℝ (fun q => levelHeight u t q l) p‖}

def transverseGradientValues {n : ℕ} (u : Field n) (t : ℝ) : Set ℝ :=
  {r | ∃ (p : Transverse n) (z : ℝ), r = ‖fderiv ℝ (fun q => u t q z) p‖}

theorem levelSlopeValues_nonempty {n : ℕ} (u : Field n) {s : Set ℝ}
    (hs : s.Nonempty) (t : ℝ) : (levelSlopeValues u s t).Nonempty := by
  obtain ⟨l,hl⟩ := hs
  exact ⟨_,0,l,hl,rfl⟩

theorem transverseGradientValues_nonempty {n : ℕ} (u : Field n) (t : ℝ) :
    (transverseGradientValues u t).Nonempty :=
  ⟨_,0,0,rfl⟩

/-- Quantitative ε bounds on nonnegative values control their real supremum,
including its required upper-boundedness at every sufficiently large time. -/
private theorem uniform_bounds_sSup {V : ℝ → Set ℝ}
    (hne : ∀ t, (V t).Nonempty) (hpos : ∀ t r, r ∈ V t → 0 ≤ r)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ r ∈ V t, r < ε) :
    (∀ᶠ t in atTop, BddAbove (V t)) ∧ Tendsto (fun t => sSup (V t)) atTop (𝓝 0) := by
  constructor
  · filter_upwards [hsmall 1 one_pos] with t ht
    exact ⟨1, fun r hr => (ht r hr).le⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with t ht
    have hB : ∀ r ∈ V t, r ≤ ε/2 := fun r hr => (ht r hr).le
    have hsup : sSup (V t) ≤ ε/2 := csSup_le (hne t) hB
    obtain ⟨r,hr⟩ := hne t
    have hnonneg : 0 ≤ sSup (V t) :=
      (hpos t r hr).trans (le_csSup ⟨ε/2, fun _ h => hB _ h⟩ hr)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using
      (hsup.trans_lt (half_lt_self hε))

theorem LevelDecay.suprema {n : ℕ} {u : Field n} {s : Set ℝ} (h : LevelDecay u s)
    (hs : s.Nonempty) :
    (∀ᶠ t in atTop, BddAbove (levelSlopeValues u s t)) ∧
      Tendsto (fun t => sSup (levelSlopeValues u s t)) atTop (𝓝 0) := by
  apply uniform_bounds_sSup (levelSlopeValues_nonempty u hs)
  · rintro t _ ⟨p,l,_,rfl⟩
    exact norm_nonneg _
  · intro ε hε
    filter_upwards [h ε hε] with t ht
    rintro _ ⟨p,l,hl,rfl⟩
    exact ht p l hl

theorem TransverseDecay.suprema {n : ℕ} {u : Field n} (h : TransverseDecay u) :
    (∀ᶠ t in atTop, BddAbove (transverseGradientValues u t)) ∧
      Tendsto (fun t => sSup (transverseGradientValues u t)) atTop (𝓝 0) := by
  apply uniform_bounds_sSup (transverseGradientValues_nonempty u)
  · rintro t _ ⟨p,z,rfl⟩
    exact norm_nonneg _
  · intro ε hε
    filter_upwards [h ε hε] with t ht
    rintro _ ⟨p,z,rfl⟩
    exact ht p z

end HYM080
