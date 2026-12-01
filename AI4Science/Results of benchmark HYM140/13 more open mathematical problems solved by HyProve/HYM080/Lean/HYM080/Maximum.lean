import HYM080.Statement
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A parabolic comparison principle for a bounded function on an unbounded spatial
strip. The diffusion directions may depend on the contact point and need not span
space. The concrete spatial penalty uses the **sum** of squared Euclidean norms,
not the square of the product's maximum norm. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators InnerProductSpace
namespace HYM080

/-- A second derivative along a straight line with velocity held fixed. -/
def lineSecond {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X → ℝ) (x v : X) : ℝ :=
  iteratedDeriv 2 (fun s : ℝ => g (x + s • v)) 0

private theorem iterated_two (g : ℝ → ℝ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  calc
    iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) := iteratedDeriv_succ
    _ = deriv (deriv g) := by rw [iteratedDeriv_one]

private theorem second_nonpos_at_max {g : ℝ → ℝ} {s : ℝ}
    (hm : IsLocalMax g s) (hc : ContinuousAt g s) : iteratedDeriv 2 g s ≤ 0 := by
  by_contra! hp
  have hd : 0 < deriv (deriv g) s := by simpa only [iterated_two] using hp
  have hm' := isLocalMin_of_deriv_deriv_pos hd hm.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 s] (fun _ => g s) := by
    filter_upwards [hm, hm'] with x hx hy using le_antisymm hx hy
  have he' : iteratedDeriv 2 g s = 0 := by
    rw [he.iteratedDeriv_eq (n := 2)]
    simp [iteratedDeriv_const]
  linarith

private theorem left_max_deriv_nonneg {g : ℝ → ℝ} {s a d : ℝ} (ha : a < s)
    (hm : IsMaxOn g (Icc a s) s) (hd : HasDerivAt g d s) : 0 ≤ d := by
  have ht : a - s ∈ posTangentConeAt (Icc a s) s :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a s).segment_subset (right_mem_Icc.mpr ha.le) (left_mem_Icc.mpr ha.le))
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt ht
  have hm' : (a - s) * d ≤ 0 := by simpa using h
  by_contra! hn
  exact (mul_pos_of_neg_of_neg (sub_neg.mpr ha) hn).not_ge hm'

/-- On a compact time interval, a continuous function positive somewhere and
nonpositive outside a fixed spatial ball attains a positive global maximum. -/
private theorem positive_strip_maximum
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {a b : ℝ} {s : Set X} {Z : ℝ → X → ℝ}
    (hs : IsClosed s) (hc : ContinuousOn (Function.uncurry Z) (Icc a b ×ˢ s))
    (hin : ∃ t ∈ Icc a b, ∃ x ∈ s, 0 < Z t x)
    (hout : ∃ R : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ s, R ≤ ‖x‖ → Z t x ≤ 0) :
    ∃ t ∈ Icc a b, ∃ x ∈ s, 0 < Z t x ∧
      ∀ u ∈ Icc a b, ∀ y ∈ s, Z u y ≤ Z t x := by
  obtain ⟨w, hw, y, hy, hwpos⟩ := hin
  obtain ⟨R, hR⟩ := hout
  let B := Metric.closedBall (0 : X) (max R ‖y‖)
  have hyB : y ∈ B := by simp [B, Metric.mem_closedBall]
  let S := Icc a b ×ˢ (B ∩ s)
  have hcomp : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right hs)
  have hne : S.Nonempty := ⟨(w,y), hw, hyB, hy⟩
  have hsub : S ⊆ Icc a b ×ˢ s := fun x hx => ⟨hx.1,hx.2.2⟩
  obtain ⟨⟨t,x⟩, hx, hm⟩ := hcomp.exists_isMaxOn hne (hc.mono hsub)
  have hpos : 0 < Z t x := hwpos.trans_le ((isMaxOn_iff.mp hm) (w,y) ⟨hw,hyB,hy⟩)
  refine ⟨t,hx.1,x,hx.2.2,hpos,?_⟩
  intro t' ht' y' hy'
  by_cases hB : y' ∈ B
  · exact (isMaxOn_iff.mp hm) (t',y') ⟨ht',hB,hy'⟩
  · have hnorm : max R ‖y‖ < ‖y'‖ := by simpa [B, Metric.mem_closedBall] using hB
    exact (hR t' ht' y' hy' ((le_max_left _ _).trans hnorm.le)).trans hpos.le

/-- Comparison for a pointwise parabolic inequality on a closed spatial set.
`G` is its open part where the PDE is applied. The finite family of directions
can vary with time and position. `ψ` is a positive coercive penalty whose
directional trace is bounded above by `B`. -/
theorem parabolic_maximum_of_line_trace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {ι : Type*} [Fintype ι] {a b K B : ℝ} {D G : Set X} {W : ℝ → X → ℝ}
    {v : ℝ → X → ι → X} {ψ : X → ℝ}
    (hD : IsClosed D) (hG : IsOpen G) (hGD : G ⊆ D) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ D))
    (hbounded : ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ D, W t x ≤ M)
    (hinit : ∀ x ∈ D, W a x ≤ 0)
    (hboundary : ∀ t ∈ Icc a b, ∀ x ∈ D, x ∉ G → W t x ≤ 0)
    (hpenCont : Continuous ψ) (hpenPos : ∀ x, 1 ≤ ψ x)
    (hcoercive : ∀ m : ℝ, ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → m ≤ ψ x)
    (hpenDir : ∀ t ∈ Ioc a b, ∀ x ∈ G, ∀ i,
      ContDiffAt ℝ 2 (fun s : ℝ => ψ (x + s • v t x i)) 0)
    (hpenTrace : ∀ t ∈ Ioc a b, ∀ x ∈ G, ∑ i, lineSecond ψ x (v t x i) ≤ B)
    (hinterior : ∀ t ∈ Ioc a b, ∀ x ∈ G, 0 < W t x →
      DifferentiableAt ℝ (fun u => W u x) t ∧
      (∀ i, ContDiffAt ℝ 2 (fun s : ℝ => W t (x + s • v t x i)) 0) ∧
      deriv (fun u => W u x) t ≤ ∑ i, lineSecond (W t) x (v t x i) + K * W t x) :
    ∀ t ∈ Icc a b, ∀ x ∈ D, W t x ≤ 0 := by
  classical
  intro w hw y hy
  by_contra! hwpos
  let m (t : ℝ) := Real.exp (-(K + 1) * (t-a))
  have hm (t : ℝ) : 0 < m t := Real.exp_pos _
  have hmle {t : ℝ} (ht : a ≤ t) : m t ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht)
  let P (t : ℝ) (x : X) := ψ x + B * (t - a)
  have hP {t : ℝ} (ht : a ≤ t) (x : X) : 0 < P t x := by
    have hh := mul_nonneg hB (sub_nonneg.mpr ht)
    dsimp [P]
    linarith [hpenPos x]
  let ε := m w * W w y / (2 * P w y)
  have hε : 0 < ε := div_pos (mul_pos (hm w) hwpos) (by linarith [hP hw.1 y])
  let Z (t : ℝ) (x : X) := m t * W t x - ε * P t x
  have hZw : 0 < Z w y := by
    have hId : ε * (2 * P w y) = m w * W w y :=
      div_mul_cancel₀ _ (ne_of_gt (by linarith [hP hw.1 y]))
    dsimp only [Z]
    nlinarith [mul_pos (hm w) hwpos]
  have hc : ContinuousOn (Function.uncurry Z) (Icc a b ×ˢ D) := by
    have hc1 : Continuous (fun x : ℝ × X => m x.1) := by dsimp [m]; fun_prop
    have hc2 : Continuous (fun x : ℝ × X => ε * P x.1 x.2) := by
      dsimp [P]
      exact continuous_const.mul ((hpenCont.comp continuous_snd).add
        (continuous_const.mul (continuous_fst.sub continuous_const)))
    exact (hc1.continuousOn.mul hW).sub hc2.continuousOn
  obtain ⟨M,hM⟩ := hbounded
  obtain ⟨R,hR⟩ := hcoercive (max M 0 / ε)
  have hout : ∀ t ∈ Icc a b, ∀ x ∈ D, R ≤ ‖x‖ → Z t x ≤ 0 := by
    intro t ht x hx hxR
    have hu : m t * W t x ≤ max M 0 :=
      calc
        m t * W t x ≤ m t * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM t ht x hx).trans (le_max_left _ _)) (hm t).le
        _ ≤ 1 * max M 0 := mul_le_mul_of_nonneg_right (hmle ht.1) (le_max_right _ _)
        _ = _ := one_mul _
    have hh := (div_le_iff₀ hε).mp (hR x hxR)
    have hh' := mul_nonneg hB (sub_nonneg.mpr ht.1)
    dsimp only [Z,P]
    nlinarith [mul_nonneg hε.le hh']
  obtain ⟨t,ht,x,hx,hZ,hMax⟩ :=
    positive_strip_maximum hD hc ⟨w,hw,y,hy,hZw⟩ ⟨R,hout⟩
  have hWpos : 0 < W t x := by
    have hP' := mul_pos hε (hP ht.1 x)
    have hmul : 0 < m t * W t x := by dsimp only [Z] at hZ; linarith
    exact (mul_pos_iff_of_pos_left (hm t)).mp hmul
  have hag : a < t := lt_of_le_of_ne ht.1 (fun h => hWpos.not_ge (h ▸ hinit x hx))
  have hxG : x ∈ G := by by_contra h; exact hWpos.not_ge (hboundary t ht x hx h)
  have ht' : t ∈ Ioc a b := ⟨hag,ht.2⟩
  obtain ⟨hdt,hds,hPDE⟩ := hinterior t ht' x hxG hWpos
  let Wt := deriv (fun s => W s x) t
  have hmt : HasDerivAt m (-(K + 1) * m t) t := by
    have h0 : HasDerivAt (fun s : ℝ => -(K+1) * (s-a)) (-(K+1)) t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const a).const_mul (-(K+1)))
    simpa only [m, mul_comm] using h0.exp
  have hPt : HasDerivAt (fun s => ε * P s x) (ε * B) t := by
    simpa only [P, Pi.add_apply, id_eq, zero_add, mul_one] using
      (((hasDerivAt_const t (ψ x)).add (((hasDerivAt_id t).sub_const a).const_mul B)).const_mul ε)
  have hZt : HasDerivAt (fun s => Z s x)
      (-(K + 1) * m t * W t x + m t * Wt - ε * B) t := by
    exact (hmt.fun_mul hdt.hasDerivAt).fun_sub hPt
  have htm : IsMaxOn (fun s => Z s x) (Icc a t) t :=
    isMaxOn_iff.mpr fun s hs => hMax s ⟨hs.1,hs.2.trans ht.2⟩ x hx
  have htime := left_max_deriv_nonneg hag htm hZt
  have hxmax : IsLocalMax (Z t) x :=
    (isMaxOn_iff.mpr (fun y' hy' => hMax t ht y' (hGD hy')) : IsMaxOn (Z t) G x).isLocalMax
      (hG.mem_nhds hxG)
  have hdir (i : ι) : m t * lineSecond (W t) x (v t x i) ≤
      ε * lineSecond ψ x (v t x i) := by
    let wv := v t x i
    let A (s : ℝ) := W t (x + s • wv)
    let q (s : ℝ) := ψ (x + s • wv)
    let Q (s : ℝ) := q s + B * (t-a)
    have ha2 : ContDiffAt ℝ 2 A 0 := hds i
    have hq2 : ContDiffAt ℝ 2 q 0 := hpenDir t ht' x hxG i
    have hQ2 : ContDiffAt ℝ 2 Q 0 := hq2.add contDiffAt_const
    let zf (s : ℝ) := m t * A s - ε * Q s
    have hz2 : ContDiffAt ℝ 2 zf 0 := (contDiffAt_const.mul ha2).sub
      (contDiffAt_const.mul hQ2)
    have hcurve : ContinuousAt (fun s : ℝ => x + s • wv) 0 := by fun_prop
    have hml : IsLocalMax zf 0 := by
      have hf : IsLocalMax (Z t) (x + (0 : ℝ) • wv) := by simpa using hxmax
      exact hf.comp_continuous (g := fun s : ℝ => x + s • wv) (b := 0) hcurve
    have hzneg := second_nonpos_at_max hml hz2.continuousAt
    have hEq : iteratedDeriv 2 zf 0 =
        m t * iteratedDeriv 2 A 0 - ε * iteratedDeriv 2 q 0 := by
      rw [show zf = (fun s => m t * A s) - (fun s => ε * Q s) by rfl,
          iteratedDeriv_sub (contDiffAt_const.mul ha2) (contDiffAt_const.mul hQ2),
          iteratedDeriv_const_mul _ ha2, iteratedDeriv_const_mul _ hQ2]
      have hQ : iteratedDeriv 2 Q 0 = iteratedDeriv 2 q 0 := by
        simpa only [Q, add_comm] using
          (iteratedDeriv_const_add (f := q) (x := (0 : ℝ)) (by decide : 0 < 2) (B * (t-a)))
      rw [hQ]
    rw [hEq] at hzneg
    exact sub_nonpos.mp hzneg
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdir i)
  simp only [← Finset.mul_sum] at hs
  have hs' := mul_le_mul_of_nonneg_left (hpenTrace t ht' x hxG) hε.le
  have hw' := mul_le_mul_of_nonneg_left hPDE (hm t).le
  dsimp only [Wt] at htime
  nlinarith only [htime, hs, hs', hw', mul_pos (hm t) hWpos]

/-- Separation of the two transverse sites. -/
def twoPointSeparation {n : ℕ} (x : (Transverse n × Transverse n) × ℝ) : ℝ :=
  ‖x.1.2 - x.1.1‖

/-- The coercive function used to localize two-point maxima. -/
def twoPointPenalty {n : ℕ} (x : (Transverse n × Transverse n) × ℝ) : ℝ :=
  1 + ‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2 + x.2 ^ 2

private theorem twoPointPenalty_on_line {n : ℕ} (x v : (Transverse n × Transverse n) × ℝ) :
    (fun s : ℝ => twoPointPenalty (x + s • v)) =
    (fun s : ℝ => twoPointPenalty x +
      s * (2 * (inner ℝ x.1.1 v.1.1 + inner ℝ x.1.2 v.1.2 + x.2*v.2)) +
      s^2 * (‖v.1.1‖^2 + ‖v.1.2‖^2 + v.2^2)) := by
  ext s
  change 1 + ‖x.1.1 + s • v.1.1‖^2 + ‖x.1.2 + s • v.1.2‖^2 + (x.2 + s * v.2)^2 = _
  simp only [twoPointPenalty, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem second_quadratic (A B C : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => A + t * B + t^2 * C) 0 = 2*C := by
  have h1 (t : ℝ) : HasDerivAt (fun s : ℝ => A + s * B + s^2 * C) (B+(2*t)*C) t := by
    simpa using (((hasDerivAt_const t A).fun_add ((hasDerivAt_id t).mul_const B)).fun_add
      (((hasDerivAt_id t).fun_pow 2).mul_const C))
  have heq : deriv (fun t : ℝ => A + t * B + t^2 * C) = fun t => B + (2*t)*C :=
    funext fun t => (h1 t).deriv
  rw [iterated_two, heq]
  simp

theorem twoPointPenalty_lineSecond {n : ℕ} (x v : (Transverse n × Transverse n) × ℝ) :
    lineSecond twoPointPenalty x v = 2*(‖v.1.1‖^2 + ‖v.1.2‖^2 + v.2^2) := by
  rw [lineSecond, twoPointPenalty_on_line, second_quadratic]

/-- The two-point form of the maximum principle. All bounds on directions use
the usual product norm; the sharper isometry bound is not needed here. -/
theorem twoPoint_maximum {n : ℕ} {ι : Type*} [Fintype ι] {a b H K C : ℝ}
    {W : ℝ → (Transverse n × Transverse n) × ℝ → ℝ}
    {v : ℝ → (Transverse n × Transverse n) × ℝ → ι → (Transverse n × Transverse n) × ℝ}
    (hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hW : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ {x | twoPointSeparation x ≤ H}))
    (hb : ∃ M : ℝ, ∀ t ∈ Icc a b, ∀ x, twoPointSeparation x ≤ H → W t x ≤ M)
    (hi : ∀ x, twoPointSeparation x ≤ H → W a x ≤ 0)
    (hzero : ∀ t ∈ Icc a b, ∀ x, twoPointSeparation x = 0 → W t x ≤ 0)
    (houter : ∀ t ∈ Icc a b, ∀ x, twoPointSeparation x = H → W t x ≤ 0)
    (hv : ∀ t ∈ Ioc a b, ∀ x, twoPointSeparation x ∈ Ioo 0 H → ∀ i, ‖v t x i‖ ≤ C)
    (hop : ∀ t ∈ Ioc a b, ∀ x, twoPointSeparation x ∈ Ioo 0 H → 0 < W t x →
      DifferentiableAt ℝ (fun u => W u x) t ∧
      (∀ i, ContDiffAt ℝ 2 (fun s : ℝ => W t (x + s • v t x i)) 0) ∧
      deriv (fun u => W u x) t ≤ ∑ i, lineSecond (W t) x (v t x i) + K * W t x) :
    ∀ t ∈ Icc a b, ∀ x, twoPointSeparation x ≤ H → W t x ≤ 0 := by
  classical
  let D : Set ((Transverse n × Transverse n) × ℝ) := {x | twoPointSeparation x ≤ H}
  let G : Set ((Transverse n × Transverse n) × ℝ) := {x | twoPointSeparation x ∈ Ioo 0 H}
  let B : ℝ := (Fintype.card ι : ℝ) * (6 * C^2)
  have hsep : Continuous (twoPointSeparation (n := n)) := by unfold twoPointSeparation; fun_prop
  have hD : IsClosed D := isClosed_le hsep continuous_const
  have hG : IsOpen G := isOpen_Ioo.preimage hsep
  have hGD : G ⊆ D := fun _ h => h.2.le
  have hbd : ∀ t ∈ Icc a b, ∀ x ∈ D, x ∉ G → W t x ≤ 0 := by
    intro t ht x hx hn
    by_cases hz : twoPointSeparation x = 0
    · exact hzero t ht x hz
    have hp : 0 < twoPointSeparation x := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hh : twoPointSeparation x = H := le_antisymm hx
      (le_of_not_gt (fun hlt => hn ⟨hp,hlt⟩))
    exact houter t ht x hh
  have hc : Continuous (twoPointPenalty (n := n)) := by unfold twoPointPenalty; fun_prop
  have hpos (x : (Transverse n × Transverse n) × ℝ) : 1 ≤ twoPointPenalty x := by
    unfold twoPointPenalty
    nlinarith [sq_nonneg ‖x.1.1‖,sq_nonneg ‖x.1.2‖,sq_nonneg x.2]
  have hcoer (m : ℝ) : ∃ R : ℝ, ∀ x : (Transverse n × Transverse n) × ℝ,
      R ≤ ‖x‖ → m ≤ twoPointPenalty x := by
    refine ⟨m,fun x hm => hm.trans ?_⟩
    simp only [Prod.norm_def, max_le_iff, twoPointPenalty, Real.norm_eq_abs]
    have h0 : |x.2|^2 = x.2^2 := sq_abs _
    constructor
    · constructor
      · nlinarith [sq_nonneg (‖x.1.1‖ - 1/2),sq_nonneg ‖x.1.2‖,sq_nonneg x.2]
      · nlinarith [sq_nonneg (‖x.1.2‖ - 1/2),sq_nonneg ‖x.1.1‖,sq_nonneg x.2]
    · nlinarith [sq_nonneg (|x.2| - 1/2),sq_nonneg ‖x.1.1‖,sq_nonneg ‖x.1.2‖]
  have hpc (t : ℝ) (x : (Transverse n × Transverse n) × ℝ) (i : ι) :
      ContDiffAt ℝ 2 (fun s : ℝ => twoPointPenalty (x + s • v t x i)) 0 := by
    rw [twoPointPenalty_on_line]
    fun_prop
  have hsum (t : ℝ) (ht : t ∈ Ioc a b) (x : (Transverse n × Transverse n) × ℝ) (hx : x ∈ G) :
      ∑ i, lineSecond twoPointPenalty x (v t x i) ≤ B := by
    have hd (i : ι) : lineSecond twoPointPenalty x (v t x i) ≤ 6 * C^2 := by
      rw [twoPointPenalty_lineSecond]
      let w := v t x i
      have hbnd : ‖w‖ ≤ C := hv t ht x hx i
      have h1 := pow_le_pow_left₀ (norm_nonneg w.1.1)
        ((norm_fst_le w.1).trans ((norm_fst_le w).trans hbnd)) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg w.1.2)
        ((norm_snd_le w.1).trans ((norm_fst_le w).trans hbnd)) 2
      have h3 := pow_le_pow_left₀ (norm_nonneg w.2) ((norm_snd_le w).trans hbnd) 2
      rw [Real.norm_eq_abs, sq_abs] at h3
      change 2 * (‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 + w.2 ^ 2) ≤ 6 * C^2
      linarith
    simpa [B] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hd i)
  exact parabolic_maximum_of_line_trace (D := D) (G := G) (B := B) (v := v)
    hD hG hGD hK (by dsimp [B]; positivity) hW hb hi hbd hc hpos hcoer
    (fun t _ x _ i => hpc t x i) hsum hop

end HYM080
