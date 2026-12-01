import HYM080.Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Graph geometry for the whole-space translation comparison. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology
namespace HYM080

variable {n : ℕ}

/-- The ball centered at `p` with radius `‖p-q‖` lies in the region of controlled
gradient when it misses the exceptional ball. Integrate along its chord. -/
private theorem exterior_increment {g : Transverse n → ℝ} {D η : ℝ}
    (hd : ∀ x, D < ‖x‖ → DifferentiableAt ℝ g x)
    (hb : ∀ x, D < ‖x‖ → ‖fderiv ℝ g x‖ ≤ η)
    {p q : Transverse n} (hfar : D + ‖p-q‖ < ‖p‖) :
    |g p - g q| ≤ η * ‖p-q‖ := by
  let B := closedBall p ‖p-q‖
  have hB (x : Transverse n) (hx : x ∈ B) : D < ‖x‖ := by
    have hdist : ‖p-x‖ ≤ ‖p-q‖ := by
      simpa only [dist_eq_norm, norm_sub_rev x p] using mem_closedBall.mp hx
    linarith [norm_sub_norm_le p x]
  have hq : q ∈ B := by
    exact mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev q p])
  have hp : p ∈ B := mem_closedBall_self (norm_nonneg _)
  have est := (convex_closedBall p ‖p-q‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hd x (hB x hx)) (fun x hx => hb x (hB x hx)) hq hp
  simpa only [Real.norm_eq_abs] using est

/-- Cut only the exceptional ball. The exterior branch is continuous on a
neighborhood of its interface; every bounded annulus has bounded image. -/
private theorem locally_bounded_representative {γ g : Transverse n → ℝ} {R : ℝ}
    (hγ : GraphData γ) (hR : 0 < R) (heq : γ =ᵐ[volume] g)
    (hc : ContinuousOn g {p | R < ‖p‖}) :
    ∃ h : Transverse n → ℝ, Measurable h ∧ γ =ᵐ[volume] h ∧
      (∀ p, R + 1 < ‖p‖ → h p = g p) ∧
      ∀ S : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Transverse n, ‖p‖ ≤ S → |h p| ≤ M := by
  classical
  let E : Set (Transverse n) := {p | R+1 < ‖p‖}
  have hmE : MeasurableSet E := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hRinc : R < R + 1 := by linarith
  have hcE : ContinuousOn g E := hc.mono (fun _ hp => hRinc.trans hp)
  let outside := E.piecewise g (fun _ => 0)
  have hmOutside : Measurable outside :=
    hcE.measurable_piecewise continuousOn_const hmE
  obtain ⟨C, hC⟩ := hγ.locallyBounded (R+1) (by linarith)
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  let v := hγ.measurable.mk γ
  have hmv : Measurable v := hγ.measurable.measurable_mk
  let vin := fun p => max (-B) (min B (v p))
  have hmVin : Measurable vin := measurable_const.max (measurable_const.min hmv)
  have hvBound (p) : |vin p| ≤ B := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let h := E.piecewise outside vin
  have hext (p : Transverse n) (hp : R + 1 < ‖p‖) : h p = g p := by
    have hpE : p ∈ E := hp
    simp [h, outside, piecewise, hpE]
  refine ⟨h, Measurable.piecewise hmE hmOutside hmVin, ?_, hext, ?_⟩
  · have hC' := (ae_restrict_iff' measurableSet_closedBall).mp hC
    filter_upwards [hC', hγ.measurable.ae_eq_mk, heq] with p hp hv hg
    by_cases hpE : p ∈ E
    · exact hg.trans (hext p hpE).symm
    · have hpball : p ∈ closedBall (0 : Transverse n) (R+1) :=
        mem_closedBall_zero_iff.mpr (not_lt.mp hpE)
      have hbound : |γ p| ≤ B := (hp hpball).trans (le_max_right 0 C)
      have hgp : -B ≤ γ p ∧ γ p ≤ B := abs_le.mp hbound
      change γ p = E.piecewise outside vin p
      rw [piecewise_eq_of_notMem _ _ _ hpE]
      change γ p = max (-B) (min B (v p))
      change γ p = v p at hv
      rw [← hv, min_eq_right hgp.2, max_eq_right hgp.1]
  · intro S
    let K : Set (Transverse n) := closedBall 0 S ∩ {p | R+1 ≤ ‖p‖}
    have hK : IsCompact K :=
      (isCompact_closedBall (0 : Transverse n) S).inter_right (isClosed_le continuous_const continuous_norm)
    have hKc : ContinuousOn (fun p => |g p|) K :=
      (hc.mono (fun _ hp => hRinc.trans_le hp.2)).abs
    obtain ⟨M, hM⟩ := hK.bddAbove_image hKc
    refine ⟨max B M, hB.trans (le_max_left _ _), ?_⟩
    intro p hp
    by_cases hpE : p ∈ E
    · have hp' : R + 1 < ‖p‖ := hpE
      have hKp : p ∈ K := ⟨mem_closedBall_zero_iff.mpr hp, hp'.le⟩
      rw [hext p hpE]
      exact (hM (mem_image_of_mem _ hKp)).trans (le_max_right B M)
    · simpa [h, piecewise, hpE] using (hvBound p).trans (le_max_left B M)

/-- The same Borel representative works for all slopes. The additive constant
absorbs the bounded core; no global bound for the height is required. -/
theorem GraphData.exists_coarseRepresentative {γ : Transverse n → ℝ} (hγ : GraphData γ) :
    ∃ h : Transverse n → ℝ, Measurable h ∧ γ =ᵐ[volume] h ∧
      ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧
        ∀ p q : Transverse n, |h p - h q| ≤ L * ‖p - q‖ + C := by
  obtain ⟨g, heq, ⟨R₀, hR₀, hreg⟩, hgrad⟩ := hγ.exterior
  obtain ⟨h, hmeas, hae, hext, hloc⟩ :=
    locally_bounded_representative hγ hR₀ heq hreg.continuousOn
  refine ⟨h, hmeas, hae, ?_⟩
  intro L hL
  let η := L / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R, hR⟩ := hgrad η hη
  let D := max (R₀+1) R
  have hD₀ : R₀+1 ≤ D := le_max_left _ _
  have hD₁ : R ≤ D := le_max_right _ _
  have hD : 0 ≤ D := by linarith
  have hd (x : Transverse n) (hx : D < ‖x‖) : DifferentiableAt ℝ g x := by
    have hx' : R₀ < ‖x‖ := by linarith
    have hopen : IsOpen {p : Transverse n | R₀ < ‖p‖} := isOpen_lt continuous_const continuous_norm
    exact (hreg.differentiableOn_one x hx').differentiableAt (hopen.mem_nhds hx')
  have hb (x : Transverse n) (hx : D < ‖x‖) : ‖fderiv ℝ g x‖ ≤ η :=
    (hR x (hD₁.trans_lt hx)).le
  have hout (p q : Transverse n) (hfar : D + ‖p-q‖ < ‖p‖) :
      |h p - h q| ≤ η * ‖p-q‖ := by
    have hpD : D < ‖p‖ := by linarith [norm_nonneg (p-q)]
    have hqD : D < ‖q‖ := by linarith [norm_sub_norm_le p q]
    rw [hext p (hD₀.trans_lt hpD), hext q (hD₀.trans_lt hqD)]
    exact exterior_increment hd hb hfar
  let W := D + 1
  have hW : 0 < W := by dsimp [W]; linarith
  obtain ⟨M, hM, hball⟩ := hloc W
  have hgrowth (p : Transverse n) : |h p| ≤ M + η * ‖p‖ := by
    by_cases hp : ‖p‖ ≤ W
    · exact (hball p hp).trans (by nlinarith [norm_nonneg p])
    · have hWp : W < ‖p‖ := lt_of_not_ge hp
      have hpn : 0 < ‖p‖ := hW.trans hWp
      let r : ℝ := W / ‖p‖
      have hr : 0 ≤ r := div_nonneg hW.le hpn.le
      have hr₁ : r ≤ 1 := (div_le_one hpn).mpr hWp.le
      have hrn : r * ‖p‖ = W := div_mul_cancel₀ W hpn.ne'
      have ha : ‖r • p‖ = W := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hrn]
      have hdist : ‖p - r • p‖ = ‖p‖-W := by
        have hdiff : p - r • p = (1-r) • p := by rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr₁)]
        linarith only [hrn]
      have hi : |h p - h (r • p)| ≤ η * (‖p‖-W) := by
        rw [← hdist]
        apply hout
        rw [hdist]
        dsimp [W]
        linarith
      have ha' := hball (r • p) ha.le
      have htri : |h p| ≤ |h p - h (r • p)| + |h (r • p)| := by
        simpa only [sub_add_cancel] using abs_add_le (h p - h (r • p)) (h (r • p))
      nlinarith [mul_nonneg hη.le hW.le]
  refine ⟨2*M + 2*η*D, by positivity, ?_⟩
  intro p q
  by_cases hfar : D + ‖p-q‖ < ‖p‖
  · have hi := hout p q hfar
    have hmul : η * ‖p-q‖ ≤ L * ‖p-q‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [η]; linarith) (norm_nonneg _)
    exact hi.trans (by nlinarith [mul_nonneg hη.le hD])
  · have hp : ‖p‖ ≤ D + ‖p-q‖ := le_of_not_gt hfar
    have hq : ‖q‖ ≤ ‖p‖ + ‖p-q‖ := by
      have e := norm_sub_norm_le q p
      rw [norm_sub_rev q p] at e
      linarith
    have hsum := mul_le_mul_of_nonneg_left (show ‖p‖+‖q‖ ≤ 2*D+3*‖p-q‖ by linarith) hη.le
    have htri : |h p - h q| ≤ |h p| + |h q| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (h p) (h q)
    have hηL : 3 * η = L := by dsimp [η]; ring
    calc
      |h p-h q| ≤ |h p|+|h q| := htri
      _ ≤ 2*M + η*(‖p‖+‖q‖) := by linarith only [hgrowth p, hgrowth q]
      _ ≤ 2*M + η*(2*D + 3*‖p-q‖) := by linarith only [hsum]
      _ = L*‖p-q‖ + (2*M+2*η*D) := by rw [← hηL]; ring

end HYM080
