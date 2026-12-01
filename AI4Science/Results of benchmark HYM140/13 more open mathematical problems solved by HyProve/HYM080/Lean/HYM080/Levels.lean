import HYM080.Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Inverse-level facts used in HYM080. A bound for the vertical Lipschitz
constant on large times converts all-level flattening to flattening of the
solution itself, without a separate compactness argument at level one. -/

noncomputable section

open Filter Set
open scoped Topology NNReal
namespace HYM080

theorem unique_level_of_vertical_limits {v : ℝ → ℝ}
    (hc : Continuous v) (hm : StrictAnti v)
    (hleft : Tendsto v atBot (𝓝 1)) (hright : Tendsto v atTop (𝓝 0))
    {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) : ∃! z, v z = l := by
  obtain ⟨a, ha⟩ := (hleft.eventually (lt_mem_nhds hl.2)).exists
  obtain ⟨b, hb⟩ := (hright.eventually (gt_mem_nhds hl.1)).exists
  have hab : a ≤ b := by
    by_contra! hba
    exact (hm hba).not_ge ((le_of_lt ha).trans' (le_of_lt hb))
  have hin : l ∈ Icc (v b) (v a) := ⟨hb.le, ha.le⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hab hc.continuousOn hin
  exact ⟨z, hz, fun y hy => hm.injective (hy.trans hz.symm)⟩

theorem levelHeight_at_value {n : ℕ} {u : Field n} {t z : ℝ} {p : Transverse n}
    (h : Function.Injective (u t p)) : levelHeight u t p (u t p z) = z :=
  h (levelHeight_spec ⟨z, rfl⟩)

theorem slope_bound_iff_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hd : Differentiable ℝ F) (C : ℝ≥0) :
    (∀ x, ‖fderiv ℝ F x‖ ≤ (C : ℝ)) ↔ LipschitzWith C F := by
  constructor
  · intro h
    exact lipschitzWith_of_nnnorm_fderiv_le hd (fun x => h x)
  · intro h x
    exact norm_fderiv_le_of_lipschitz ℝ h

/-- At the level l = u(t,p,z), compare the inverse height at q with z.
This turns the product of a vertical and a horizontal Lipschitz constant
into a Lipschitz constant for the transverse slice of u. -/
theorem transverse_lipschitz_of_level_lipschitz {n : ℕ} {u : Field n} {t z : ℝ}
    {K L : ℝ≥0} (hrange : ∀ p : Transverse n, u t p z ∈ Ioo (0 : ℝ) 1)
    (hinv : ∀ (p : Transverse n) (l : ℝ), l ∈ Ioo (0 : ℝ) 1 → ∃! w, u t p w = l)
    (hv : ∀ q : Transverse n, LipschitzWith K (u t q))
    (hlevel : ∀ l ∈ Ioo (0 : ℝ) 1, LipschitzWith L (fun q => levelHeight u t q l)) :
    LipschitzWith (K * L) (fun q : Transverse n => u t q z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  let l := u t p z
  have hl : l ∈ Ioo (0 : ℝ) 1 := hrange p
  have hp : levelHeight u t p l = z :=
    (hinv p l hl).unique (levelHeight_spec (hinv p l hl).exists) rfl
  have hq : u t q (levelHeight u t q l) = l := levelHeight_spec (hinv q l hl).exists
  have hdiff := (hlevel l hl).dist_le_mul p q
  rw [hp, dist_comm z] at hdiff
  have hvertical := (hv q).dist_le_mul (levelHeight u t q l) z
  change dist l (u t q z) ≤ ↑(K * L) * dist p q
  calc
    dist l (u t q z) = dist (u t q (levelHeight u t q l)) (u t q z) := by rw [hq]
    _ ≤ (K : ℝ) * dist (levelHeight u t q l) z := hvertical
    _ ≤ (K : ℝ) * ((L : ℝ) * dist p q) := mul_le_mul_of_nonneg_left hdiff K.2
    _ = ↑(K * L) * dist p q := by simp [mul_assoc]

/-- The all-level hypothesis allows the choice l = u(t,p,z) at every point. -/
theorem transverseDecay_of_full_levelDecay {n : ℕ} {u : Field n}
    (hreg : RegularLevels u)
    (hrange : ∀ t : ℝ, 0 < t → ∀ (p : Transverse n) (z : ℝ), u t p z ∈ Ioo 0 1)
    (hvert : ∃ K : ℝ≥0, ∀ᶠ t : ℝ in atTop, ∀ p : Transverse n, LipschitzWith K (u t p))
    (hlevel : LevelDecay u (Ioo 0 1)) : TransverseDecay u := by
  obtain ⟨K, hK⟩ := hvert
  intro ε hε
  let δ : ℝ≥0 := ⟨ε / ((K : ℝ) + 1), by positivity⟩
  have hδ : 0 < (δ : ℝ) := div_pos hε (by positivity)
  have hεδ : ((K : ℝ) + 1) * (δ : ℝ) = ε := by
    change ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) = ε
    exact mul_div_cancel₀ ε (ne_of_gt (by positivity : 0 < (K : ℝ) + 1))
  filter_upwards [hlevel δ hδ, hK, eventually_gt_atTop (0 : ℝ)] with t ht hv htpos
  intro p z
  have hL : ∀ l ∈ Ioo (0 : ℝ) 1, LipschitzWith δ (fun q => levelHeight u t q l) := by
    intro l hl
    exact (slope_bound_iff_lipschitz (hreg.2.1 t htpos l hl) δ).mp (fun q => (ht q l hl).le)
  have h := transverse_lipschitz_of_level_lipschitz (fun q => hrange t htpos q z)
    (hreg.1 t htpos) hv hL
  have h' := norm_fderiv_le_of_lipschitz (x₀ := p) ℝ h
  rw [NNReal.coe_mul] at h'
  nlinarith

end HYM080
