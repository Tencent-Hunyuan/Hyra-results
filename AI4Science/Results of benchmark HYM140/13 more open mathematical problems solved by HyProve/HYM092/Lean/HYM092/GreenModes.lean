module

public import HYM092.GreenModeBounds
public import HYM092.GreenCalculus
public import HYM092.GreenEstimates

/-! The one-dimensional right inverses for the resonant mode and for
 frequencies at least three. Bounds include their first two derivatives
 and are uniform in the starting time and in the frequency. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HYM092.Cylinder

private theorem resonantForward_bound {T M : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T)
    (hM : 0 ≤ M) (hb : SourceBound T M g) :
    SourceBound T (6*M) (forward T 2 g) := by
  intro t ht
  have h := forward_bound hT ht (by norm_num : (1:ℝ)<2) hM hb
  norm_num at h
  exact h

theorem greenP_regular {T M : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) :
    ContinuousOn (greenP T g) (Ici T) ∧
    ContinuousOn (forward T 2 g) (Ici T) ∧
    ContinuousOn (fun t => g t-2*forward T 2 g t) (Ici T) ∧
    ∀ t ∈ Ioi T, HasDerivAt (greenP T g) (forward T 2 g t) t ∧
      HasDerivAt (forward T 2 g) (g t-2*forward T 2 g t) t := by
  have hf := forward_continuousOn 2 hg
  have hi := cubicSource_integrableOn (by linarith : 0<T) hf (resonantForward_bound hT hM hb)
  refine ⟨(tail_continuousOn hf hi).neg, hf, hg.sub (continuousOn_const.mul hf), ?_⟩
  intro t ht
  refine ⟨?_, forward_hasDerivAt 2 hg ht⟩
  change HasDerivAt (-(fun u => ∫ s in Ioi u, forward T 2 g s)) _ t
  simpa only [neg_neg] using (tail_hasDerivAt hf hi ht).neg

theorem greenP_bounds {T M t : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) (ht : T ≤ t) :
    t^2*|greenP T g t| ≤ 256*M ∧ t^3*|forward T 2 g t| ≤ 256*M ∧
      t^3*|g t-2*forward T 2 g t| ≤ 256*M := by
  have hf := forward_continuousOn 2 hg
  have hF := resonantForward_bound hT hM hb
  have hP := cubicSource_tailBound (by linarith : 0<T) hf hF ht
  have hFt := hF t ht
  have hgt := hb t ht
  have htn : 0 ≤ t^3 := pow_nonneg (by linarith) 3
  constructor
  · simp only [greenP, abs_neg]; linarith
  refine ⟨by linarith, ?_⟩
  calc
    _ ≤ t^3 * (|g t| + |2*forward T 2 g t|) := by
      apply mul_le_mul_of_nonneg_left _ htn
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (g t) (-(2*forward T 2 g t))
    _ ≤ 256*M := by rw [abs_mul]; rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; nlinarith only [hFt,hgt,hM]

theorem greenQ_regular {T n M : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T) (hn : 3 ≤ n)
    (_hM : 0 ≤ M) (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) :
    ContinuousOn (greenQ T n g) (Ici T) ∧
    ContinuousOn (greenQ₁ T n g) (Ici T) ∧
    ContinuousOn (greenQ₂ T n g) (Ici T) ∧
    ∀ t ∈ Ioi T, HasDerivAt (greenQ T n g) (greenQ₁ T n g t) t ∧
      HasDerivAt (greenQ₁ T n g) (greenQ₂ T n g t) t := by
  have hn' : 0<n-1 := by linarith
  have hF := forward_continuousOn (n+1) hg
  have hB := backward_continuousOn hT hn' hg hb
  have hQ : ContinuousOn (greenQ T n g) (Ici T) := (hF.add hB).neg.div_const _
  have hQ₁ : ContinuousOn (greenQ₁ T n g) (Ici T) :=
    ((continuousOn_const.mul hF).sub (continuousOn_const.mul hB)).div_const _
  refine ⟨hQ, hQ₁, (hg.sub (continuousOn_const.mul hQ₁)).add (continuousOn_const.mul hQ), ?_⟩
  intro t ht
  have hFd := forward_hasDerivAt (n+1) hg ht
  have hBd := backward_hasDerivAt hT hn' hg hb ht
  constructor
  · convert (hFd.add hBd).neg.div_const (2*n) using 1 <;> first | rfl | unfold greenQ₁; ring
  · convert ((hFd.const_mul (n+1)).sub (hBd.const_mul (n-1))).div_const (2*n) using 1
    · rfl
    · unfold greenQ₂ greenQ₁ greenQ
      have hn0 : n ≠ 0 := by linarith
      field_simp
      ring

theorem greenQ_bounds {T n M t : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T) (hn : 3 ≤ n)
    (hM : 0 ≤ M) (_hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) (ht : T ≤ t) :
    t^3*n^2*|greenQ T n g t| ≤ 256*n*M ∧
    t^3*n^2*|greenQ₁ T n g t| ≤ 256*n*M ∧ t^3*|greenQ₂ T n g t| ≤ 256*n*M := by
  have hA := forward_bound hT ht (show 1<n+1 by linarith) hM hb
  have hB := backward_bound hT ht (show 0<n-1 by linarith) hM hb
  have hn' : 0<n := by linarith
  have htn : 0≤t^3 := pow_nonneg (by linarith) 3
  rw [show n+1-1=n by ring, le_div_iff₀ hn'] at hA
  rw [le_div_iff₀ (by linarith : 0<n-1)] at hB
  have hAu : n * |t^3 * forward T (n+1) g t| ≤ 6*M := by
    simpa [abs_mul, abs_of_nonneg htn, mul_comm, mul_assoc, mul_left_comm] using hA
  have hBu : (n-1)*|t^3 * backward (n-1) g t| ≤ M := by
    simpa [abs_mul, abs_of_nonneg htn, mul_comm, mul_assoc, mul_left_comm] using hB
  have hu : |t^3*g t| ≤ M := by simpa [abs_mul, abs_of_nonneg htn] using hb t ht
  have hc := combineModeBounds hn hM hu hAu hBu
  dsimp only at hc
  have eQ : -(t^3*forward T (n+1) g t + t^3*backward (n-1) g t)/(2*n)
      = t^3*greenQ T n g t := by unfold greenQ; ring
  have eQ₁ : ((n+1)*(t^3*forward T (n+1) g t) - (n-1)*(t^3*backward (n-1) g t))/(2*n)
      = t^3*greenQ₁ T n g t := by unfold greenQ₁; ring
  have eQ₂ : t^3*g t - 2*(t^3*greenQ₁ T n g t) + (n^2-1)*(t^3*greenQ T n g t)
      = t^3*greenQ₂ T n g t := by unfold greenQ₂; ring
  rw [eQ,eQ₁,eQ₂] at hc
  simpa [abs_mul,abs_of_nonneg htn,mul_assoc,mul_comm,mul_left_comm] using hc

theorem greenP_sub_apply {T M L t : ℝ} {g h : ℝ → ℝ} (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hg : ContinuousOn g (Ici T)) (hbg : SourceBound T M g)
    (hh : ContinuousOn h (Ici T)) (hbh : SourceBound T L h) (ht : T ≤ t) :
    greenP T (g-h) t = greenP T g t-greenP T h t ∧
    forward T 2 (g-h) t = forward T 2 g t-forward T 2 h t ∧
    (g-h) t-2*forward T 2 (g-h) t =
      (g t-2*forward T 2 g t)-(h t-2*forward T 2 h t) := by
  have hT' : 0<T := by linarith
  have hI := (cubicSource_integrableOn hT' (forward_continuousOn 2 hg)
    (resonantForward_bound hT hM hbg)).mono_set (Ioi_subset_Ioi ht)
  have hJ := (cubicSource_integrableOn hT' (forward_continuousOn 2 hh)
    (resonantForward_bound hT hL hbh)).mono_set (Ioi_subset_Ioi ht)
  have hf : ∀ s ∈ Ioi t, forward T 2 (g-h) s = forward T 2 g s-forward T 2 h s :=
    fun _ hs => forward_sub 2 hg hh (ht.trans (le_of_lt hs))
  refine ⟨?_,forward_sub 2 hg hh ht, ?_⟩
  · simp only [greenP]
    rw [setIntegral_congr_fun measurableSet_Ioi hf, integral_sub hI hJ]
    ring
  · have he : forward T 2 (g-h) t = forward T 2 g t - forward T 2 h t := forward_sub 2 hg hh ht
    rw [he, Pi.sub_apply]
    ring

theorem greenQ_sub_apply {T n M L t : ℝ} {g h : ℝ → ℝ} (hT : 1 ≤ T) (hn : 3 ≤ n)
    (_hM : 0 ≤ M) (_hL : 0 ≤ L) (hg : ContinuousOn g (Ici T)) (hbg : SourceBound T M g)
    (hh : ContinuousOn h (Ici T)) (hbh : SourceBound T L h) (ht : T ≤ t) :
    greenQ T n (g-h) t = greenQ T n g t - greenQ T n h t ∧
    greenQ₁ T n (g-h) t = greenQ₁ T n g t - greenQ₁ T n h t ∧
    greenQ₂ T n (g-h) t = greenQ₂ T n g t - greenQ₂ T n h t := by
  have hf := forward_sub (n+1) hg hh ht
  have hb := backward_sub hT (show 0<n-1 by linarith) hg hbg hh hbh ht
  change forward T (n+1) (g-h) t = _ at hf
  change backward (n-1) (g-h) t = _ at hb
  simp only [greenQ₂,greenQ₁,greenQ,hf,hb,Pi.sub_apply]
  exact ⟨by ring,by ring,by ring⟩

theorem greenP_ode {T M t : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T) (hM : 0 ≤ M)
    (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) (ht : T < t) :
    deriv (deriv (greenP T g)) t + 2*deriv (greenP T g) t = g t := by
  have h := (greenP_regular hT hM hg hb).2.2.2
  have hlocal : deriv (greenP T g) =ᶠ[𝓝 t] forward T 2 g := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (h s hs).1.deriv
  rw [hlocal.deriv_eq, (h t ht).2.deriv, (h t ht).1.deriv]
  ring

theorem greenQ_ode {T n M t : ℝ} {g : ℝ → ℝ} (hT : 1 ≤ T) (hn : 3 ≤ n)
    (hM : 0 ≤ M) (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) (ht : T < t) :
    deriv (deriv (greenQ T n g)) t + 2*deriv (greenQ T n g) t +
      (1-n^2)*greenQ T n g t = g t := by
  have h := (greenQ_regular hT hn hM hg hb).2.2.2
  have hlocal : deriv (greenQ T n g) =ᶠ[𝓝 t] greenQ₁ T n g := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (h s hs).1.deriv
  rw [hlocal.deriv_eq, (h t ht).2.deriv, (h t ht).1.deriv, greenQ₂]
  ring

end HYM092.Cylinder
