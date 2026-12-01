module

public import HYM092.DiscRectangle
public import HYM092.DiscPullback
public import HYM092.DiscTestBounds
public import HYM092.ProfileFields

/-! The stream function has genuine weak Cartesian first derivatives
across the origin. On an annulus a directional derivative of ψφ has
an elementary radial boundary term, which tends to zero as r ↘ 0. -/

@[expose] public section
noncomputable section
open HYM092.Cylinder HYM092.Polar Real Set Filter MeasureTheory
open scoped ContDiff Interval Topology
namespace HYM092.DiscEquation

def compR (α β a : ℝ) := α*cos a+β*sin a
def compA (α β a : ℝ) := -α*sin a+β*cos a

private theorem compA_deriv (α β a : ℝ) : HasDerivAt (compA α β) (-(compR α β a)) a := by
  convert ((Real.hasDerivAt_sin a).const_mul (-α)).add ((Real.hasDerivAt_cos a).const_mul β)
    using 1
  · rfl
  · unfold compR
    ring

private theorem negexp_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-t)) t := by
  convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1
  · rfl
  · ring

def streamSource (α β : ℝ) (f : Plane → ℝ) (t a : ℝ) : ℝ :=
  exp (-t) * (-compR α β a * (streamT t a * f (t,a) + stream t a * radD f (t,a)) +
    compA α β a * (streamA t a * f (t,a) + stream t a * angD f (t,a)))

def streamBoundary (α β : ℝ) (f : Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ a in -π..π, -exp (-t) * compR α β a * (stream t a * f (t,a))

theorem stream_annulus {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ t a, f (t,a+2*π) = f (t,a)) (α β : ℝ) {A B : ℝ} (h0 : 0<A) (hB : A≤B) :
    (∫ t in A..B, ∫ a in -π..π, streamSource α β f t a) =
      streamBoundary α β f B - streamBoundary α β f A := by
  let K := uIcc A B ×ˢ uIcc (-π) π
  let W (t a : ℝ) := stream t a * f (t,a)
  let Wt (t a : ℝ) := streamT t a * f (t,a) + stream t a * radD f (t,a)
  let Wa (t a : ℝ) := streamA t a * f (t,a) + stream t a * angD f (t,a)
  let F (t a : ℝ) := -exp (-t) * compR α β a * W t a
  let G (t a : ℝ) := exp (-t) * compA α β a * W t a
  let Ft (t a : ℝ) := exp (-t) * compR α β a * W t a - exp (-t) * compR α β a * Wt t a
  let Ga (t a : ℝ) := -exp (-t) * compR α β a * W t a + exp (-t) * compA α β a * Wa t a
  have hn : ∀ z ∈ K, z.1 ≠ 0 := by
    intro z hz
    have hm := hz.1
    rw [uIcc_of_le hB] at hm
    exact (h0.trans_le hm.1).ne'
  have hs : ContinuousOn (fun z : Plane => stream z.1 z.2) K := by
    unfold stream
    apply ContinuousOn.div _ continuous_fst.continuousOn hn
    fun_prop
  have ht : ContinuousOn (fun z : Plane => streamT z.1 z.2) K := by
    unfold streamT
    apply ContinuousOn.div _ (continuous_fst.pow _).continuousOn (fun z hz => pow_ne_zero _ (hn z hz))
    fun_prop
  have ha : ContinuousOn (fun z : Plane => streamA z.1 z.2) K := by
    unfold streamA
    apply ContinuousOn.div _ continuous_fst.continuousOn hn
    fun_prop
  have hW : ContinuousOn W.uncurry K := hs.mul hf.continuous.continuousOn
  have hWt : ContinuousOn Wt.uncurry K :=
    (ht.mul hf.continuous.continuousOn).add (hs.mul (radD_smooth hf).continuous.continuousOn)
  have hWa : ContinuousOn Wa.uncurry K :=
    (ha.mul hf.continuous.continuousOn).add (hs.mul (angD_smooth hf).continuous.continuousOn)
  have hE : ContinuousOn (fun z : Plane => exp (-z.1)) K := by fun_prop
  have hR : ContinuousOn (fun z : Plane => compR α β z.2) K := by unfold compR; fun_prop
  have hU : ContinuousOn (fun z : Plane => compA α β z.2) K := by unfold compA; fun_prop
  have hF (t) (ht : t ∈ uIcc A B) (a : ℝ) :
      HasDerivAt (fun u => F u a) (Ft t a) t := by
    have htn : t ≠ 0 := by rw [uIcc_of_le hB] at ht; exact (h0.trans_le ht.1).ne'
    have h := (((negexp_deriv t).neg.mul_const (compR α β a)).mul
      ((stream_hasDerivAt_t htn a).mul (hasRadD hf t a)))
    convert h using 1
    dsimp [Ft,W,Wt]
    ring
  have hG (t a : ℝ) : HasDerivAt (G t) (Ga t a) a := by
    have h := ((compA_deriv α β a).const_mul (exp (-t))).mul
      ((stream_hasDerivAt_a t a).mul (hasAngD hf t a))
    convert h using 1
    dsimp [Ga,W,Wa]
    ring
  have hcut (t : ℝ) : G t π = G t (-π) := by
    apply at_cut
    intro a
    simp only [G,W,compA,stream,hper,mul_add,
      show (2:ℝ)*(2*π)=2*π+2*π by ring,←add_assoc,sin_add_two_pi,cos_add_two_pi]
  calc
    _ = ∫ t in A..B, ∫ a in -π..π, Ft t a + Ga t a := by
      apply intervalIntegral.integral_congr
      intro t _
      apply intervalIntegral.integral_congr
      intro a _
      dsimp [Ft,Ga,W,Wt,Wa,streamSource]
      ring
    _ = _ := rectangle_green (F:=F) (G:=G) (Ft:=Ft) (Ga:=Ga)
      ((hE.neg.mul hR).mul hW) (((hE.mul hR).mul hW).sub ((hE.mul hR).mul hWt))
      (((hE.neg.mul hR).mul hW).add ((hE.mul hU).mul hWa))
      (fun t ht a _ => hF t ht a) (fun t _ a _ => hG t a) (fun t _ => hcut t)

theorem stream_boundary_decay {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (α β : ℝ) :
    Tendsto (streamBoundary α β (pulled φ)) atTop (𝓝 0) := by
  obtain ⟨D,hD,hb⟩ := Polar.test_boundary_estimates hφ
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [hb,eventually_gt_atTop (1 : ℝ)] with t h ht
    have h0 : 0 < t := by linarith
    have he : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
      (C := exp (-t) * (|α| + |β|) * (4 * (D + |φ 0|)))
    intro a ha
    rw [uIoc_of_le (by linarith [pi_pos])] at ha
    have hφa : |pulled φ (t,a)| ≤ D + |φ 0| := by
      calc
        _ = |(φ (Polar.cylPoint t a) - φ 0) + φ 0| := by simp [pulled]
        _ ≤ |φ (Polar.cylPoint t a) - φ 0| + |φ 0| := abs_add_le .. 
        _ ≤ _ := add_le_add ((h a ha).1.trans ((mul_le_mul_of_nonneg_left he hD).trans_eq (mul_one D))) le_rfl
    have hs : |stream t a| ≤ 4 := by
      rw [stream,abs_div,abs_mul,abs_of_pos h0,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ h0]
      linarith [Real.abs_sin_le_one (2*a)]
    have hR : |compR α β a| ≤ |α| + |β| := by
      calc
        _ ≤ |α*cos a| + |β*sin a| := abs_add_le ..
        _ ≤ _ := by
          rw [abs_mul,abs_mul]
          exact add_le_add ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg α)).trans_eq (mul_one |α|))
            ((mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg β)).trans_eq (mul_one _))
    simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hR (exp_pos _).le)
      (mul_le_mul hs hφa (abs_nonneg _) (by norm_num)) (by positivity) (by positivity)
  · simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (|α|+|β|)).mul_const
      (4*(D+|φ 0|))).mul_const |π - -π|)

end HYM092.DiscEquation
