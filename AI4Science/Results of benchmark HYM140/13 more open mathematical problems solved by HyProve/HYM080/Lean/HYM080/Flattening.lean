import HYM080.Statement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From radial parabolic comparison to flattening. Two time intervals are
used. On the first one a positive intercept decreases to zero, so that no
bound on the initial slopes of the inverse level graphs is needed. -/

noncomputable section

open Filter Set
open scoped Topology NNReal
namespace HYM080

def ShiftLE {n : ℕ} (u : Field n) (φ : ℝ → ℝ → ℝ) (t : ℝ)
    (p q : Transverse n) (z : ℝ) : Prop :=
  u t q (z + φ t ‖q - p‖) ≤ u t p z

/-- Comparison with a smooth radial supersolution on a finite time strip.
The differential inequality is imposed only at strictly positive distances. -/
def RadialComparison {n : ℕ} (u : Field n) : Prop :=
  ∀ (τ T H : ℝ) (φ : ℝ → ℝ → ℝ), 0 < τ → τ < T → 0 < H →
    ContDiff ℝ 2 (fun a : ℝ × ℝ => φ a.1 a.2) →
    (∀ t ∈ Ioc τ T, ∀ r ∈ Ioo 0 H,
      4 / (1 + (deriv (φ t) r) ^ 2) * deriv (deriv (φ t)) r ≤
        deriv (fun s => φ s r) t) →
    (∀ (p q : Transverse n) (z : ℝ), ‖q - p‖ ≤ H → ShiftLE u φ τ p q z) →
    (∀ t ∈ Icc τ T, ∀ (p : Transverse n) (z : ℝ), ShiftLE u φ t p p z) →
    (∀ t ∈ Icc τ T, ∀ (p q : Transverse n) (z : ℝ), ‖q - p‖ = H → ShiftLE u φ t p q z) →
    ∀ t ∈ Icc τ T, ∀ (p q : Transverse n) (z : ℝ), ‖q - p‖ ≤ H → ShiftLE u φ t p q z

private def shape (ell H : ℝ) (I B : ℝ → ℝ) (t r : ℝ) : ℝ :=
  ell * r + I t + B t * r * (2 * H - r)

private theorem shape_dr (ell H : ℝ) (I B : ℝ → ℝ) (t r : ℝ) :
    HasDerivAt (shape ell H I B t) (ell + 2 * B t * (H - r)) r := by
  unfold shape
  convert (((hasDerivAt_id r).const_mul ell).add_const (I t)).add
    (((hasDerivAt_id r).const_mul (B t)).mul ((hasDerivAt_const r (2 * H)).sub (hasDerivAt_id r)))
    using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq]
    ring

private theorem shape_drr (ell H : ℝ) (I B : ℝ → ℝ) (t r : ℝ) :
    deriv (deriv (shape ell H I B t)) r = -2 * B t := by
  have he : deriv (shape ell H I B t) = fun w => ell + 2 * B t * (H - w) :=
    funext fun w => (shape_dr ell H I B t w).deriv
  rw [he]
  have hd := (((hasDerivAt_const r H).sub (hasDerivAt_id r)).const_mul (2 * B t)).const_add ell
  change HasDerivAt (fun w => ell + 2 * B t * (H - w)) (2 * B t * (0 - 1)) r at hd
  rw [hd.deriv]
  ring

private theorem shape_dt (ell H : ℝ) {I B : ℝ → ℝ} {i b t : ℝ}
    (hI : HasDerivAt I i t) (hB : HasDerivAt B b t) (r : ℝ) :
    deriv (fun s => shape ell H I B s r) t = i + b * r * (2 * H - r) := by
  exact ((hI.const_add (ell * r)).add ((hB.mul_const r).mul_const (2 * H - r))).deriv

private def diffusionFloor (ell H : ℝ) : ℝ := 4 / (1 + (ell + 2 * H) ^ 2)

private theorem diffusionFloor_pos (ell H : ℝ) : 0 < diffusionFloor ell H := by
  unfold diffusionFloor
  positivity

private theorem diffusionFloor_le {ell H r B : ℝ} (hℓ : 0 ≤ ell)
    (hr : 0 ≤ r) (hrH : r ≤ H) (hB : B ∈ Icc (0 : ℝ) 1) :
    diffusionFloor ell H ≤ 4 / (1 + (ell + 2 * B * (H - r)) ^ 2) := by
  have hp : 0 ≤ ell + 2 * B * (H - r) :=
    by nlinarith [mul_nonneg hB.1 (sub_nonneg.mpr hrH)]
  have hb : ell + 2 * B * (H - r) ≤ ell + 2 * H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hB.2) (sub_nonneg.mpr hrH)]
  have hs := pow_le_pow_left₀ hp hb 2
  unfold diffusionFloor
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private def warm (ell H C c : ℝ) : ℝ → ℝ → ℝ :=
  shape ell H (fun t => C - c * (t - 1)) (fun _ => 1)

private def cool (ell H d t₀ : ℝ) : ℝ → ℝ → ℝ :=
  shape ell H (fun _ => 0) (fun t => Real.exp (-d * (t - t₀)))

private theorem warm_inequality {ell H C t r : ℝ} (hℓ : 0 ≤ ell) (hr : r ∈ Ioo 0 H) :
    let φ := warm ell H C (diffusionFloor ell H)
    4 / (1 + (deriv (φ t) r) ^ 2) * deriv (deriv (φ t)) r ≤ deriv (fun s => φ s r) t := by
  dsimp only [warm]
  set c := diffusionFloor ell H
  have hI : HasDerivAt (fun s : ℝ => C - c * (s - 1)) (-c) t := by
    convert (((hasDerivAt_id t).sub_const 1).const_mul c).const_sub C using 1 <;> first | rfl | ring
  rw [(shape_dr ..).deriv, shape_drr, shape_dt _ _ hI (hasDerivAt_const t (1 : ℝ))]
  have hμ := diffusionFloor_le (B := 1) hℓ hr.1.le hr.2.le (by norm_num)
  have hc := diffusionFloor_pos ell H
  change 4 / (1 + (ell + 2 * 1 * (H - r)) ^ 2) * (-2 * 1) ≤
    -(diffusionFloor ell H) + 0 * r * (2 * H - r)
  linarith

private theorem cool_inequality {ell H t₀ t r : ℝ} (hℓ : 0 ≤ ell)
    (hH : 0 < H) (ht : t₀ ≤ t) (hr : r ∈ Ioo 0 H) :
    let d := diffusionFloor ell H / H ^ 2
    let φ := cool ell H d t₀
    4 / (1 + (deriv (φ t) r) ^ 2) * deriv (deriv (φ t)) r ≤ deriv (fun s => φ s r) t := by
  dsimp only [cool]
  set d := diffusionFloor ell H / H ^ 2
  set B := Real.exp (-d * (t - t₀))
  have hd : 0 < d := div_pos (diffusionFloor_pos ..) (sq_pos_of_pos hH)
  have hB : 0 < B := Real.exp_pos _
  have hB1 : B ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sub_nonneg.mpr ht))
  have hdb : HasDerivAt (fun s : ℝ => Real.exp (-d * (s - t₀))) (-d * B) t := by
    convert (((hasDerivAt_id t).sub_const t₀).const_mul (-d)).exp using 1
    all_goals dsimp [B]
    all_goals ring
  rw [(shape_dr ..).deriv, shape_drr, shape_dt _ _ (hasDerivAt_const t (0 : ℝ)) hdb]
  have hμ := diffusionFloor_le (B := B) hℓ hr.1.le hr.2.le ⟨hB.le, hB1⟩
  have hs : r * (2 * H - r) ≤ H ^ 2 := by nlinarith [sq_nonneg (H - r)]
  have hdH : d * H ^ 2 = diffusionFloor ell H :=
    div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hH))
  have hcoef : d * (r * (2 * H - r)) ≤ 2 * (4 / (1 + (ell + 2 * B * (H - r)) ^ 2)) := by
    have hh := mul_le_mul_of_nonneg_left hs hd.le
    have hp := diffusionFloor_pos ell H
    linarith
  have hh := mul_le_mul_of_nonneg_right hcoef hB.le
  change 4 / (1 + (ell + 2 * B * (H - r)) ^ 2) * (-2 * B) ≤ 0 + -d * B * r * (2 * H - r)
  linarith only [hh]

private theorem shift_increase {n : ℕ} {u : Field n} {t z b b' : ℝ}
    {p q : Transverse n} (hmono : Antitone (u t q)) (hb : b ≤ b')
    (hs : u t q (z + b) ≤ u t p z) : u t q (z + b') ≤ u t p z :=
  (hmono (add_le_add le_rfl hb)).trans hs


/-- A coarse Lipschitz bound with additive constant D improves, at positive
times, to a genuine Lipschitz bound with an exponentially decaying excess.
The radius, the waiting time and the decay rate are independent of z, p and q. -/
theorem shift_relaxation_bound {n : ℕ} {u : Field n} {L ell C : ℝ}
    (hcomp : RadialComparison u) (hmono : ∀ t : ℝ, 0 < t → ∀ p : Transverse n, Antitone (u t p))
    (hL : 0 ≤ L) (hLell : L < ell) (hC : 0 ≤ C)
    (hcoarse : ∀ t : ℝ, 0 < t → ∀ (p q : Transverse n) (z : ℝ),
      u t q (z + (L * ‖q - p‖ + C)) ≤ u t p z) :
    ∃ t₀ H d : ℝ, 0 < t₀ ∧ 0 < H ∧ 0 < d ∧
      ∀ t : ℝ, t₀ ≤ t → ∀ (p q : Transverse n) (z : ℝ),
        u t q (z + (ell + 2 * H * Real.exp (-d * (t - t₀))) * ‖q - p‖) ≤ u t p z := by
  let D := C + 1
  let H := (D + 1) / (ell - L)
  let c := diffusionFloor ell H
  let t₀ := 1 + D / c
  let d := c / H ^ 2
  have hD : 0 < D := by dsimp [D]; linarith
  have hH : 0 < H := div_pos (by linarith) (sub_pos.mpr hLell)
  have hc : 0 < c := diffusionFloor_pos .. 
  have ht₀ : 1 < t₀ := by dsimp [t₀]; linarith [div_pos hD hc]
  have ht₀pos : 0 < t₀ := lt_trans (by norm_num) ht₀
  have hd : 0 < d := div_pos hc (sq_pos_of_pos hH)
  have hHgap : H * (ell - L) = D + 1 := div_mul_cancel₀ _ (sub_pos.mpr hLell).ne'
  have far : ∀ {r : ℝ}, H ≤ r → L * r + C ≤ ell * r := by
    intro r hr
    have hb := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hLell.le)
    dsimp [D] at hHgap
    linarith
  have stop : c * (t₀ - 1) = D := by
    dsimp [t₀]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have intercept : ∀ {t : ℝ}, t ≤ t₀ → 0 ≤ D - c * (t - 1) := by
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right ht 1) hc.le
    linarith
  have hwarm : ∀ (p q : Transverse n) (z : ℝ), ‖q - p‖ ≤ H →
      ShiftLE u (warm ell H D c) t₀ p q z := by
    apply hcomp 1 t₀ H (warm ell H D c) (by norm_num) ht₀ hH
    · unfold warm shape
      fun_prop
    · intro t ht r hr
      exact warm_inequality (hL.trans hLell.le) hr
    · intro p q z hrad
      apply shift_increase (hmono 1 (by norm_num) q) ?_ (hcoarse 1 (by norm_num) p q z)
      dsimp [warm, shape, D]
      have hquad := mul_nonneg (norm_nonneg (q-p)) (show 0 ≤ 2 * H - ‖q-p‖ by linarith)
      have hlin := mul_le_mul_of_nonneg_right hLell.le (norm_nonneg (q-p))
      linarith
    · intro t ht p z
      unfold ShiftLE warm shape
      simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero, zero_add]
      exact hmono t (lt_of_lt_of_le (by norm_num) ht.1) p (by linarith [intercept ht.2])
    · intro t ht p q z hr
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      apply shift_increase (hmono t htpos q) ?_ (hcoarse t htpos p q z)
      rw [hr]
      dsimp [warm, shape]
      have hquad := mul_nonneg hH.le (show 0 ≤ 2 * H - H by linarith)
      linarith [far (r := H) le_rfl, intercept ht.2]
    · exact ⟨ht₀.le, le_rfl⟩
  refine ⟨t₀, H, d, ht₀pos, hH, hd, ?_⟩
  intro t ht p q z
  have htpos := lt_of_lt_of_le ht₀pos ht
  by_cases hr : ‖q-p‖ ≤ H
  · have hcold : ShiftLE u (cool ell H d t₀) t p q z := by
      apply hcomp t₀ (t+1) H (cool ell H d t₀) ht₀pos (by linarith) hH
      · unfold cool shape
        fun_prop
      · intro s hs r hrad
        exact cool_inequality (hL.trans hLell.le) hH hs.1.le hrad
      · intro p' q' z' hr'
        simpa [ShiftLE, warm, cool, shape, stop] using hwarm p' q' z' hr'
      · intro s hs p' z'
        simp [ShiftLE, cool, shape]
      · intro s hs p' q' z' hr'
        have hspos := lt_of_lt_of_le ht₀pos hs.1
        apply shift_increase (hmono s hspos q') ?_ (hcoarse s hspos p' q' z')
        rw [hr']
        dsimp [cool, shape]
        have hquad := mul_nonneg (mul_nonneg (Real.exp_pos (-d * (s - t₀))).le hH.le)
          (show 0 ≤ 2 * H - H by linarith)
        linarith [far (r := H) le_rfl]
      · exact ⟨ht, by linarith⟩
      · exact hr
    apply shift_increase (hmono t htpos q) ?_ hcold
    dsimp [cool, shape]
    have hh := mul_nonneg (Real.exp_pos (-d * (t-t₀))).le (sq_nonneg ‖q-p‖)
    linarith
  · apply shift_increase (hmono t htpos q) ?_ (hcoarse t htpos p q z)
    have hbonus := mul_nonneg (mul_nonneg (show 0 ≤ 2 * H by linarith) (Real.exp_pos (-d * (t-t₀))).le)
      (norm_nonneg (q-p))
    linarith [far (le_of_not_ge hr)]

/-- Pointwise horizontal comparison of a strictly decreasing profile bounds
the Lipschitz constant of each of its inverse levels by the same K. -/
theorem level_lipschitz_of_shift {n : ℕ} {u : Field n} {t l : ℝ} (K : ℝ≥0)
    (hv : ∀ p : Transverse n, StrictAnti (u t p))
    (hl : ∀ p : Transverse n, ∃ z, u t p z = l)
    (hshift : ∀ (p q : Transverse n) (z : ℝ), u t q (z + (K : ℝ) * ‖q - p‖) ≤ u t p z) :
    LipschitzWith K (fun p => levelHeight u t p l) := by
  have one_side (p q : Transverse n) : levelHeight u t q l - levelHeight u t p l ≤
      (K : ℝ) * ‖q-p‖ := by
    have h := hshift p q (levelHeight u t p l)
    rw [levelHeight_spec (hl p)] at h
    by_contra! hd
    have hx : levelHeight u t p l + (K : ℝ) * ‖q-p‖ < levelHeight u t q l := by linarith
    have hbad := hv q hx
    rw [levelHeight_spec (hl q)] at hbad
    exact (not_lt_of_ge h) hbad
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := one_side p q
  have h2 := one_side q p
  rw [norm_sub_rev] at h1
  exact ⟨by linarith, h2⟩

/-- Reduction to the radial comparison principle and the coarse translating
envelopes; both of those are genuine analytic inputs. -/
theorem levelDecay_of_radialComparison {n : ℕ} {u : Field n}
    (hcomp : RadialComparison u) (hv : ∀ t : ℝ, 0 < t → ∀ p : Transverse n, StrictAnti (u t p))
    (hlev : ∀ t : ℝ, 0 < t → ∀ (p : Transverse n) l, l ∈ Ioo (0 : ℝ) 1 → ∃ z, u t p z = l)
    (hcoarse : ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ (p q : Transverse n) (z : ℝ), u t q (z + (L * ‖q-p‖ + C)) ≤ u t p z) :
    LevelDecay u (Ioo 0 1) := by
  intro ε hε
  obtain ⟨C, hC, htrans⟩ := hcoarse (ε/4) (by linarith)
  obtain ⟨t₀, H, d, ht₀, hH, hd, hs⟩ := shift_relaxation_bound
    (ell := ε/2) hcomp (fun t ht p => (hv t ht p).antitone) (by linarith : 0 ≤ ε/4)
    (by linarith : ε/4 < ε/2) hC htrans
  have htime : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  have hE : Tendsto (fun t : ℝ => Real.exp (-d * (t-t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (htime.const_mul_atTop_of_neg (by linarith : -d < 0))
  have hK : Tendsto (fun t : ℝ => ε/2 + 2 * H * Real.exp (-d * (t-t₀))) atTop (𝓝 (ε/2)) := by
    simpa using (hE.const_mul (2 * H)).const_add (ε/2)
  filter_upwards [hK.eventually (gt_mem_nhds (by linarith : ε/2 < ε)), eventually_ge_atTop t₀]
    with t hbelow ht
  intro p l hl
  let K : ℝ≥0 := ⟨ε/2 + 2 * H * Real.exp (-d*(t-t₀)), by positivity⟩
  have htpos := lt_of_lt_of_le ht₀ ht
  have hL := level_lipschitz_of_shift K (hv t htpos) (fun q => hlev t htpos q l hl) (hs t ht)
  exact (norm_fderiv_le_of_lipschitz (x₀ := p) ℝ hL).trans_lt hbelow

end HYM080
