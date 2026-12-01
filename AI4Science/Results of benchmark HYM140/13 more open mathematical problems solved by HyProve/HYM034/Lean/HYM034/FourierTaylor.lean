module

public import HYM034.FourierAverage

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Fourier

theorem HasBound.scale {s B : ℝ} {f : ℝ → ℝ} (hf : HasBound s f B) (c : ℝ) :
    HasBound s (fun t => c*f t) (|c| * B) := by
  obtain ⟨a,ha,hr,hv,hn⟩ := hf
  refine ⟨_,weightedFourierSummable_const_mul ha (c:ℂ), realFourierCoefficients_const_mul hr c,
    fun t => (realFourierSeries_real_mul c a t).trans (by rw [hv]), ?_⟩
  rw [fourierNorm_const_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem HasBound.sub {s B C : ℝ} {f g : ℝ → ℝ} (hs : 0 ≤ s) (hf : HasBound s f B)
    (hg : HasBound s g C) : HasBound s (fun t => f t - g t) (B+C) := by
  simpa [sub_eq_add_neg] using hf.add hs (hg.scale (-1))

theorem HasBound.continuous {s B : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : HasBound s f B) :
    Continuous f := by
  obtain ⟨a,ha,_,hv,_⟩ := hf
  rw [← funext hv]
  exact (realFourierSeries_contDiff hs ha).continuous

def CurveBound (s : ℝ) (X : ℝ → Plane) (B : ℝ) := HasBound s (fun t => (X t).1) B ∧ HasBound s (fun t => (X t).2) B

theorem CurveBound.mono {s B C : ℝ} {X : ℝ → Plane} (h : CurveBound s X B) (hle : B ≤ C) :
    CurveBound s X C := ⟨h.1.mono hle,h.2.mono hle⟩

theorem CurveBound.norm_le {s B : ℝ} {X : ℝ → Plane} (hs : 0 ≤ s) (h : CurveBound s X B) (t : ℝ) :
    ‖X t‖ ≤ B := by rw [Prod.norm_mk]; exact max_le (h.1.norm_le hs t) (h.2.norm_le hs t)

def segment (X Y : ℝ → Plane) (t x : ℝ) : Plane := (1-t) • X x + t • Y x

theorem segment_bound {s r : ℝ} {X Y : ℝ → Plane} (hs : 0 ≤ s) (hX : CurveBound s X r)
    (hY : CurveBound s Y r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    CurveBound s (segment X Y t) r := by
  have hc : |1-t| * r + |t| * r = r := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]; ring
  exact ⟨hc ▸ (hX.1.scale (1-t)).add hs (hY.1.scale t),hc ▸ (hX.2.scale (1-t)).add hs (hY.2.scale t)⟩

def clip (t : ℝ) := max 0 (min t 1)
theorem clip_mem (t : ℝ) : clip t ∈ Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
theorem clip_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by simp [clip,ht.1,ht.2]
theorem continuous_clip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)

def partialDeriv (f : Plane → ℝ) (v : Plane) (z : Plane) := fderiv ℝ f z v
private theorem analytic_partial {f : Plane → ℝ} {z : Plane} (hf : AnalyticAt ℝ f z) (v : Plane) :
    AnalyticAt ℝ (partialDeriv f v) z :=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hf.fderiv

theorem partial_sum (f : Plane → ℝ) (z u : Plane) :
    fderiv ℝ f z u = partialDeriv f (1,0) z*u.1 + partialDeriv f (0,1) z*u.2 := by
  have h : u = u.1 • ((1,0):Plane) + u.2 • ((0,1):Plane) := by ext <;> simp
  conv_lhs => rw [h,map_add,map_smul,map_smul]
  simp [partialDeriv,smul_eq_mul,mul_comm]

/-- A common neighborhood and uniform bounds for composition with a scalar
germ and both of its dx partialDeriv derivatives. -/
structure ScalarBounds (f : Plane → ℝ) (r M : ℝ) : Prop where
  analytic : ∀ z : Plane, ‖z‖ ≤ r → AnalyticAt ℝ f z
  value : ∀ {s : ℝ} {X : ℝ → Plane}, 0 ≤ s → CurveBound s X r → HasBound s (f ∘ X) M
  dx : ∀ {s : ℝ} {X : ℝ → Plane}, 0 ≤ s → CurveBound s X r → HasBound s (partialDeriv f (1,0) ∘ X) M
  dy : ∀ {s : ℝ} {X : ℝ → Plane}, 0 ≤ s → CurveBound s X r → HasBound s (partialDeriv f (0,1) ∘ X) M

theorem local_scalar_bounds {f : Plane → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ScalarBounds f r M := by
  obtain ⟨r₀,hr₀,ha⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨M₁,r₁,hM₁,hr₁,h₁⟩ := analytic_substitution hf
  obtain ⟨M₂,r₂,_,hr₂,h₂⟩ := analytic_substitution (analytic_partial hf (1,0))
  obtain ⟨M₃,r₃,_,hr₃,h₃⟩ := analytic_substitution (analytic_partial hf (0,1))
  let r := min (r₀/2) (min r₁ (min r₂ r₃))
  let M := max M₁ (max M₂ M₃)
  have hr : 0 < r := lt_min (by positivity) (lt_min hr₁ (lt_min hr₂ hr₃))
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_max_left _ _)
  have e₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e₂ : r ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₃ : r ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,M,hr,hM,⟨?_,?_,?_,?_⟩⟩
  · intro z hz
    apply ha
    rw [dist_zero_right]
    exact hz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  · intro s X hs hx
    exact (h₁ hs (hx.1.mono e₁) (hx.2.mono e₁)).mono (le_max_left _ _)
  · intro s X hs hx
    exact (h₂ hs (hx.1.mono e₂) (hx.2.mono e₂)).mono ((le_max_left _ _).trans (le_max_right _ _))
  · intro s X hs hx
    exact (h₃ hs (hx.1.mono e₃) (hx.2.mono e₃)).mono ((le_max_right _ _).trans (le_max_right _ _))

private theorem segment_continuous {s r : ℝ} {X Y : ℝ → Plane} (hs : 0 < s)
    (hX : CurveBound s X r) (hY : CurveBound s Y r) :
    Continuous (fun z : ℝ × ℝ => segment X Y (clip z.1) z.2) := by
  have hx : Continuous X := (hX.1.continuous hs).prodMk (hX.2.continuous hs)
  have hy : Continuous Y := (hY.1.continuous hs).prodMk (hY.2.continuous hs)
  unfold segment
  exact ((continuous_const.sub (continuous_clip.comp continuous_fst)).smul (hx.comp continuous_snd)).add
    ((continuous_clip.comp continuous_fst).smul (hy.comp continuous_snd))

def along (f : Plane → ℝ) (X Y : ℝ → Plane) (t x : ℝ) :=
  fderiv ℝ f (segment X Y (clip t) x) (Y x-X x)

private theorem continuous_along {s r M : ℝ} {f : Plane → ℝ} {X Y : ℝ → Plane}
    (hb : ScalarBounds f r M) (hs : 0 < s) (hX : CurveBound s X r) (hY : CurveBound s Y r) :
    Continuous (along f X Y).uncurry := by
  have hx : Continuous X := (hX.1.continuous hs).prodMk (hX.2.continuous hs)
  have hy : Continuous Y := (hY.1.continuous hs).prodMk (hY.2.continuous hs)
  apply continuous_iff_continuousAt.mpr
  intro z
  have ha := hb.analytic _ ((segment_bound hs.le hX hY (clip_mem z.1)).norm_le hs.le z.2)
  exact (ha.fderiv.continuousAt.comp (f := fun z : ℝ × ℝ => segment X Y (clip z.1) z.2)
    (segment_continuous hs hX hY).continuousAt).clm_apply
    ((hy.sub hx).comp continuous_snd).continuousAt

private theorem segment_ftc {s r M : ℝ} {f : Plane → ℝ} {X Y : ℝ → Plane}
    (hb : ScalarBounds f r M) (hs : 0 < s) (hX : CurveBound s X r) (hY : CurveBound s Y r) (x : ℝ) :
    f (Y x)-f (X x) = ∫ t in (0:ℝ)..1, along f X Y t x := by
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => f (segment X Y u x)) (along f X Y t x) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hz := hb.analytic _ ((segment_bound hs.le hX hY ht).norm_le hs.le x)
    have hseg : HasDerivAt (fun u => segment X Y u x) (Y x-X x) t := by
      convert (((hasDerivAt_id t).const_sub 1).smul_const (X x)).add
        ((hasDerivAt_id t).smul_const (Y x)) using 1
      · funext u; simp [segment, sub_eq_add_neg,add_comm]
      · simp [sub_eq_add_neg,add_comm]
    simpa [along,clip_eq ht,Function.comp_def] using hz.differentiableAt.hasFDerivAt.comp_hasDerivAt t hseg
  have hc : Continuous (fun t => along f X Y t x) := (continuous_along hb hs hX hY).comp (continuous_id.prodMk continuous_const)
  simpa [segment] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)).symm

theorem difference_bound {s r M D : ℝ} {f : Plane → ℝ} {X Y : ℝ → Plane}
    (hb : ScalarBounds f r M) (hs : 0 < s) (hX : CurveBound s X r) (hY : CurveBound s Y r)
    (hd : CurveBound s (fun x => Y x-X x) D) :
    HasBound s (fun x => f (Y x)-f (X x)) (2*M*D) := by
  apply average_bound hs.le (continuous_along hb hs hX hY) _ ((hb.value hs.le hY).sub hs.le (hb.value hs.le hX)) (segment_ftc hb hs hX hY)
  intro t ht
  let Z := segment X Y (clip t)
  have hz := segment_bound hs.le hX hY (clip_mem t)
  have h := ((hb.dx hs.le hz).mul hs.le hd.1).add hs.le ((hb.dy hs.le hz).mul hs.le hd.2)
  have e : along f X Y t = fun x => partialDeriv f (1,0) (Z x)*(Y x-X x).1 +
      partialDeriv f (0,1) (Z x)*(Y x-X x).2 := funext fun x => partial_sum f (Z x) _
  rw [e,show 2*M*D = M*D + M*D by ring]
  exact h

theorem ScalarBounds.restrict {f : Plane → ℝ} {r R M N : ℝ} (h : ScalarBounds f R M)
    (hr : r ≤ R) (hM : M ≤ N) : ScalarBounds f r N :=
  ⟨fun z hz => h.analytic z (hz.trans hr),
   fun hs hx => (h.value hs (hx.mono hr)).mono hM,
   fun hs hx => (h.dx hs (hx.mono hr)).mono hM,
   fun hs hx => (h.dy hs (hx.mono hr)).mono hM⟩

structure SecondBounds (f : Plane → ℝ) (r M : ℝ) : Prop where
  base : ScalarBounds f r M
  dx : ScalarBounds (partialDeriv f (1,0)) r M
  dy : ScalarBounds (partialDeriv f (0,1)) r M

theorem local_second_bounds {f : Plane → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ SecondBounds f r M := by
  obtain ⟨a,A,ha,hA,h₀⟩ := local_scalar_bounds hf
  obtain ⟨b,B,hb,_,h₁⟩ := local_scalar_bounds (analytic_partial hf (1,0))
  obtain ⟨c,C,hc,_,h₂⟩ := local_scalar_bounds (analytic_partial hf (0,1))
  refine ⟨min a (min b c),max A (max B C),lt_min ha (lt_min hb hc),hA.trans_le (le_max_left _ _),
    h₀.restrict (min_le_left _ _) (le_max_left _ _),
    h₁.restrict ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)),
    h₂.restrict ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem taylor_bound {s r M D : ℝ} {f : Plane → ℝ} {X Y : ℝ → Plane}
    (hb : SecondBounds f r M) (hs : 0 < s) (hD : 0 ≤ D)
    (hX : CurveBound s X r) (hY : CurveBound s Y r) (hd : CurveBound s (fun x => Y x-X x) D) :
    HasBound s (fun x => f (Y x)-f (X x)-fderiv ℝ f (X x) (Y x-X x)) (4*M*D^2) := by
  let lin := fun x => fderiv ℝ f (X x) (Y x-X x)
  have hlin : HasBound s lin (M*D + M*D) := by
    rw [show lin = _ from funext (fun x => partial_sum f (X x) (Y x-X x))]
    exact ((hb.base.dx hs.le hX).mul hs.le hd.1).add hs.le ((hb.base.dy hs.le hX).mul hs.le hd.2)
  have hcont := (continuous_along hb.base hs hX hY).sub ((hlin.continuous hs).comp continuous_snd)
  have houtput := (((hb.base.value hs.le hY).sub hs.le (hb.base.value hs.le hX)).sub hs.le hlin)
  refine average_bound (f := fun t x => along f X Y t x - lin x) hs.le hcont ?_ houtput ?_
  · intro t ht
    let Z := segment X Y (clip t)
    have hz : CurveBound s Z r := segment_bound hs.le hX hY (clip_mem t)
    have hd' : CurveBound s (fun x => Z x-X x) D := by
      have e (x : ℝ) : Z x-X x = t • (Y x-X x) := by
        dsimp [Z,segment]
        rw [clip_eq ht,sub_smul,one_smul,smul_sub]
        abel
      simp_rw [e]
      have hle : |t| * D ≤ D := by rw [abs_of_nonneg ht.1]; exact mul_le_of_le_one_left hD ht.2
      exact ⟨(hd.1.scale t).mono hle,(hd.2.scale t).mono hle⟩
    have h₁ := difference_bound hb.dx hs hX hz hd'
    have h₂ := difference_bound hb.dy hs hX hz hd'
    have he (x : ℝ) : along f X Y t x - lin x =
        (partialDeriv f (1,0) (Z x)-partialDeriv f (1,0) (X x))*(Y x-X x).1 +
        (partialDeriv f (0,1) (Z x)-partialDeriv f (0,1) (X x))*(Y x-X x).2 := by
      change fderiv ℝ f (Z x) _ - fderiv ℝ f (X x) _ = _
      rw [partial_sum,partial_sum]
      ring
    simp_rw [he]
    rw [show 4*M*D^2 = (2*M*D)*D + (2*M*D)*D by ring]
    exact (h₁.mul hs.le hd.1).add hs.le (h₂.mul hs.le hd.2)
  · intro x
    rw [intervalIntegral.integral_sub]
    · rw [← segment_ftc hb.base hs hX hY x]
      simp [lin]
    · exact ((continuous_along hb.base hs hX hY).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _

end HYM034.Fourier
