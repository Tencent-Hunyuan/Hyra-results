module

public import HYM034.Foundation.Proofs.MultilinearFourier

@[expose] public section

/-! Analytic substitution on arbitrary small periodic curves, uniformly in
the Fourier weight. The orbit curves in the Newton iteration need not be circles. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics MeasureTheory HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Fourier

def HasBound (s : ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ a : ℤ → ℂ, WeightedFourierSummable s a ∧ RealFourierCoefficients a ∧
    (∀ x, realFourierSeries a x = f x) ∧ fourierNorm s a ≤ B

theorem HasBound.mono {s B C : ℝ} {f : ℝ → ℝ} (h : HasBound s f B) (hBC : B ≤ C) :
    HasBound s f C := by
  obtain ⟨a,ha,hr,he,hn⟩ := h
  exact ⟨a,ha,hr,he,hn.trans hBC⟩

theorem HasBound.add {s B C : ℝ} {f g : ℝ → ℝ} (hs : 0 ≤ s)
    (hf : HasBound s f B) (hg : HasBound s g C) : HasBound s (fun t => f t + g t) (B+C) := by
  obtain ⟨a,ha,har,av,an⟩ := hf
  obtain ⟨b,hb,hbr,bv,bn⟩ := hg
  exact ⟨_,weightedFourierSummable_add ha hb, realFourierCoefficients_add har hbr,
    fun x => (realFourierSeries_add hs ha hb x).trans (by rw [av,bv]),
    (fourierNorm_add ha hb).trans (add_le_add an bn)⟩

theorem HasBound.mul {s B C : ℝ} {f g : ℝ → ℝ} (hs : 0 ≤ s)
    (hf : HasBound s f B) (hg : HasBound s g C) : HasBound s (fun t => f t * g t) (B*C) := by
  obtain ⟨a,ha,har,av,an⟩ := hf
  obtain ⟨b,hb,hbr,bv,bn⟩ := hg
  refine ⟨_,weightedFourierSummable_convolution hs ha hb, realFourierCoefficients_convolution hs ha hb har hbr,
    fun x => (realFourierSeries_convolution hs ha hb har hbr x).trans (by rw [av,bv]), ?_⟩
  exact (fourierNorm_convolution hs ha hb).trans (mul_le_mul an bn (fourierNorm_nonneg _ _) ((fourierNorm_nonneg _ _).trans an))

theorem HasBound.norm_le {s B : ℝ} {f : ℝ → ℝ} (hs : 0 ≤ s) (hf : HasBound s f B) (x : ℝ) :
    ‖f x‖ ≤ B := by
  obtain ⟨a,ha,har,hv,hn⟩ := hf
  have h := complexFourierSeries_norm_le ha (z := (x : ℂ)) (by simpa)
  rw [complexFourierSeries_real_value har, Complex.norm_real, hv] at h
  exact h.trans hn

theorem analytic_substitution_order {f : Plane → ℝ} {m : ℕ} (ha : AnalyticAt ℝ f 0)
    (horder : f =O[𝓝 (0:Plane)] (fun x => ‖x‖^m)) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {s R : ℝ} {u v : ℝ → ℝ}, 0 ≤ s → 0 ≤ R → R ≤ r →
      HasBound s u R → HasBound s v R → HasBound s (fun t => f (u t,v t)) (C*R^m) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨C,Q,hC,hQ,hpbound⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  obtain ⟨η,hη,heval⟩ := Metric.eventually_nhds_iff.mp hp.eventually_hasSum
  let r := min (η/2) (1/(4*Q))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hzero := powerSeries_lower_terms_zero hp horder
  refine ⟨2*C*(2*Q)^m,r,by positivity,hr,?_⟩
  intro s R u v hs hR hRr hu hv
  have hpoint (t : ℝ) : ‖(u t,v t)‖ < η := by
    rw [Prod.norm_mk]
    exact ((max_le (hu.norm_le hs t) (hv.norm_le hs t)).trans hRr).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hη))
  obtain ⟨a,ha,har,hae,han⟩ := hu
  obtain ⟨b,hb,hbr,hbe,hbn⟩ := hv
  let term := fun n : ℕ => multilinearFourierCoeff (p (n+m)) a b
  have ht n := multilinearFourier_properties (p (n+m)) hs hR ha hb har hbr han hbn
  have hq : 2*Q*R ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*Q)).mp (min_le_right (η/2) (1/(4*Q)))
    apply (mul_le_mul_of_nonneg_left hRr (by positivity : 0 ≤ 2*Q)).trans
    dsimp [r]; linarith
  let M := C*(2*Q*R)^m
  have hnorm n : fourierNorm s (term n) ≤ M * (1/2 : ℝ)^n := by
    calc
      _ ≤ ‖p (n+m)‖*(2*R)^(n+m) := (ht n).2.2.2
      _ ≤ (C*Q^(n+m))*(2*R)^(n+m) := mul_le_mul_of_nonneg_right (hpbound _) (by positivity)
      _ = M*(2*Q*R)^n := by dsimp [M]; simp only [pow_add,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n) (by dsimp [M]; positivity)
  have hmaj : Summable (fun n : ℕ => M*(1/2 : ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left _
  have hsum := hmaj.of_nonneg_of_le (fun n => fourierNorm_nonneg s (term n)) hnorm
  refine ⟨sumFourierCoeff term,weightedFourierSummable_sum hs (fun n => (ht n).1) hsum,
    realFourierCoefficients_sum (fun n => (ht n).2.1), ?_, ?_⟩
  · intro t
    rw [realFourierSeries_sum hs (fun n => (ht n).1) hsum]
    have hargs : planeFourierSeries a b t = (u t,v t) := Prod.ext (hae t) (hbe t)
    have haSum := heval (y := (u t, v t)) (by simpa [Metric.mem_ball,dist_zero_right] using hpoint t)
    have hlow : ∑ n ∈ Finset.range m, p n (fun _ => (u t,v t)) = 0 :=
      Finset.sum_eq_zero fun n hn => hzero n (Finset.mem_range.mp hn) _
    have htail : HasSum (fun n => p (n+m) (fun _ => (u t,v t))) (f (u t,v t)) := by
      apply (hasSum_nat_add_iff (f := fun n => p n (fun _ => (u t,v t))) m).mpr
      simpa [hlow] using haSum
    trans ∑' n, p (n+m) (fun _ => (u t,v t))
    · apply tsum_congr
      intro n
      exact ((ht n).2.2.1 t).trans (congrArg (fun y : Plane => p (n+m) (fun _ => y)) hargs)
    · exact htail.tsum_eq
  · calc
      _ ≤ ∑' n, fourierNorm s (term n) := fourierNorm_sum_le hs (fun n => (ht n).1) hsum
      _ ≤ ∑' n : ℕ, M*(1/2 : ℝ)^n := hsum.tsum_le_tsum hnorm hmaj
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp [M]; ring

theorem analytic_substitution {f : Plane → ℝ} (ha : AnalyticAt ℝ f 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {s : ℝ} {u v : ℝ → ℝ}, 0 ≤ s →
      HasBound s u r → HasBound s v r → HasBound s (fun t => f (u t,v t)) C := by
  have ho : f =O[𝓝 (0:Plane)] (fun _ => (1:ℝ)) := ha.continuousAt.isBigO
  obtain ⟨C,r,hC,hr,h⟩ := analytic_substitution_order (m := 0) ha (by simpa only [pow_zero] using ho)
  exact ⟨C,r,hC,hr, fun hs hu hv => by simpa using h hs hr.le le_rfl hu hv⟩

end HYM034.Fourier
