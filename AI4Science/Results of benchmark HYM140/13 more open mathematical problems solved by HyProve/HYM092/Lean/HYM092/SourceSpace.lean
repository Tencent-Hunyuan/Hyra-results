module

public import HYM092.GreenDefs
public import HYM092.ModeData
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Weighted continuous sources for the Fourier Green operators. The scalar
mode stores t³g. Component k of the l¹ space stores (2k+3)t³g_k. The weight
is part of the representation so both spaces inherit completeness. -/

@[expose] public section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace HYM092.Cylinder

abbrev Ray (T : ℝ) := ↥(Ici T)
abbrev LowSource (T : ℝ) := Ray T →ᵇ ℝ
abbrev HighSource (T : ℝ) := lp (fun _ : ℕ => LowSource T) 1

/-- Extend a half-line function to its left by the endpoint value. -/
def rayPoint (T t : ℝ) : Ray T := ⟨max t T, le_max_right t T⟩

theorem continuous_rayPoint (T : ℝ) : Continuous (rayPoint T) :=
  (continuous_id.max continuous_const).subtype_mk _

theorem rayPoint_of_mem {T t : ℝ} (ht : T ≤ t) :
    rayPoint T t = (⟨t,ht⟩ : Ray T) := Subtype.ext (max_eq_left ht)

def rawLow {T : ℝ} (l : LowSource T) (t : ℝ) : ℝ :=
  l (rayPoint T t) / (max t T)^3

def rawHigh {T : ℝ} (h : HighSource T) (k : ℕ) (t : ℝ) : ℝ :=
  rawLow (h k) t / freq (k+1)

theorem high_freq_pos (k : ℕ) : 0 < freq (k+1) := by
  unfold freq
  positivity

theorem rawLow_continuous {T : ℝ} (hT : 1 ≤ T) (l : LowSource T) :
    Continuous (rawLow l) := by
  refine (l.continuous.comp (continuous_rayPoint T)).div
    ((continuous_id.max continuous_const).pow 3) ?_
  intro t
  have h : 0 < max t T := lt_of_lt_of_le (by linarith : 0 < T) (le_max_right _ _)
  exact pow_ne_zero _ h.ne'

theorem rawLow_continuousOn {T : ℝ} (hT : 1 ≤ T) (l : LowSource T) :
    ContinuousOn (rawLow l) (Ici T) := (rawLow_continuous hT l).continuousOn

theorem rawHigh_continuousOn {T : ℝ} (hT : 1 ≤ T) (h : HighSource T) (k : ℕ) :
    ContinuousOn (rawHigh h k) (Ici T) :=
  (rawLow_continuousOn hT (h k)).div_const _

theorem rawLow_bound {T : ℝ} (hT : 1 ≤ T) (l : LowSource T) :
    SourceBound T ‖l‖ (rawLow l) := by
  intro t ht
  have hpos : 0 < t := lt_of_lt_of_le (by linarith : 0 < T) ht
  rw [rawLow, rayPoint_of_mem ht, max_eq_left ht, abs_div, abs_of_pos (pow_pos hpos _),
    mul_div_cancel₀ _ (pow_ne_zero 3 hpos.ne')]
  exact l.norm_coe_le_norm ⟨t,ht⟩

theorem rawHigh_bound {T : ℝ} (hT : 1 ≤ T) (h : HighSource T) (k : ℕ) :
    SourceBound T (‖h k‖ / freq (k+1)) (rawHigh h k) := by
  intro t ht
  rw [rawHigh, abs_div, abs_of_pos (high_freq_pos k), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (rawLow_bound hT (h k) t ht) (high_freq_pos k).le

@[simp] theorem rawLow_sub {T : ℝ} (l m : LowSource T) (t : ℝ) :
    rawLow (l-m) t = rawLow l t - rawLow m t := by
  change (l (rayPoint T t) - m (rayPoint T t)) / (max t T)^3 = _
  simp only [rawLow, sub_div]

@[simp] theorem rawHigh_sub {T : ℝ} (h j : HighSource T) (k : ℕ) (t : ℝ) :
    rawHigh (h-j) k t = rawHigh h k t - rawHigh j k t := by
  change rawLow (h k - j k) t / freq (k+1) = _
  simp only [rawHigh, rawLow_sub, sub_div]

@[simp] theorem rawLow_zero (T t : ℝ) : rawLow (0 : LowSource T) t = 0 := by
  change (0 : ℝ) / (max t T)^3 = 0
  simp

@[simp] theorem rawHigh_zero (T : ℝ) (k : ℕ) (t : ℝ) : rawHigh (0 : HighSource T) k t = 0 := by
  change rawLow (0 : LowSource T) t / freq (k+1) = 0
  simp

@[simp] theorem rawLow_add {T : ℝ} (l m : LowSource T) (t : ℝ) :
    rawLow (l+m) t = rawLow l t + rawLow m t := by
  change (l (rayPoint T t) + m (rayPoint T t)) / (max t T)^3 = _
  simp only [rawLow, add_div]

@[simp] theorem rawHigh_add {T : ℝ} (h j : HighSource T) (k : ℕ) (t : ℝ) :
    rawHigh (h+j) k t = rawHigh h k t + rawHigh j k t := by
  change rawLow (h k + j k) t / freq (k+1) = _
  simp only [rawHigh, rawLow_add, add_div]

@[simp] theorem rawLow_neg {T : ℝ} (l : LowSource T) (t : ℝ) :
    rawLow (-l) t = -rawLow l t := by
  change (-l (rayPoint T t)) / (max t T)^3 = _
  simp only [rawLow, neg_div]

@[simp] theorem rawHigh_neg {T : ℝ} (h : HighSource T) (k : ℕ) (t : ℝ) :
    rawHigh (-h) k t = -rawHigh h k t := by
  change rawLow (-h k) t / freq (k+1) = _
  simp only [rawHigh, rawLow_neg, neg_div]

@[simp] theorem rawLow_smul {T : ℝ} (c : ℝ) (l : LowSource T) (t : ℝ) :
    rawLow (c • l) t = c * rawLow l t := by
  change (c * l (rayPoint T t)) / (max t T)^3 = _
  simp only [rawLow, mul_div_assoc]

@[simp] theorem rawHigh_smul {T : ℝ} (c : ℝ) (h : HighSource T) (k : ℕ) (t : ℝ) :
    rawHigh (c • h) k t = c * rawHigh h k t := by
  change rawLow (c • h k) t / freq (k+1) = _
  simp only [rawHigh, rawLow_smul, mul_div_assoc]

theorem highSource_summable {T : ℝ} (h : HighSource T) :
    Summable (fun k : ℕ => ‖h k‖) := by
  simpa using (lp.memℓp h).summable (by norm_num)

theorem highSource_norm_eq {T : ℝ} (h : HighSource T) :
    ‖h‖ = ∑' k : ℕ, ‖h k‖ := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) h

theorem rawLow_weight {T : ℝ} (hT : 1 ≤ T) (l : LowSource T) (x : Ray T) :
    (x : ℝ)^3 * rawLow l x = l x := by
  have hn : (x : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith : 0 < T) x.property)
  rw [rawLow, rayPoint_of_mem x.property, max_eq_left x.property]
  exact mul_div_cancel₀ _ (pow_ne_zero 3 hn)

theorem rawHigh_frequency {T : ℝ} (h : HighSource T) (k : ℕ) (t : ℝ) :
    freq (k+1) * rawHigh h k t = rawLow (h k) t :=
  mul_div_cancel₀ _ (high_freq_pos k).ne'

theorem rawHigh_weight {T : ℝ} (hT : 1 ≤ T) (h : HighSource T) (k : ℕ) (x : Ray T) :
    (x : ℝ)^3 * (freq (k+1) * rawHigh h k x) = h k x := by
  rw [rawHigh_frequency, rawLow_weight hT]

theorem lowSource_ext_raw {T : ℝ} (hT : 1 ≤ T) {l l' : LowSource T}
    (h : ∀ t, T ≤ t → rawLow l t = rawLow l' t) : l=l' := by
  ext x
  rw [← rawLow_weight hT l x, ← rawLow_weight hT l' x, h x x.property]

theorem highSource_ext_raw {T : ℝ} (hT : 1 ≤ T) {g g' : HighSource T}
    (h : ∀ k t, T ≤ t → rawHigh g k t = rawHigh g' k t) : g=g' := by
  apply lp.ext
  funext k
  apply lowSource_ext_raw hT
  intro t ht
  rw [← rawHigh_frequency g k t, ← rawHigh_frequency g' k t, h k t ht]

theorem lowSource_norm_le_of_raw {T : ℝ} (hT : 1 ≤ T) (l : LowSource T)
    (M : ℝ) (hM : 0 ≤ M) (hb : SourceBound T M (rawLow l)) : ‖l‖ ≤ M := by
  apply (BoundedContinuousFunction.norm_le hM).mpr
  intro x
  have hx : 0 ≤ (x : ℝ) := le_trans (by linarith : 0 ≤ T) x.property
  rw [Real.norm_eq_abs, ← rawLow_weight hT l x, abs_mul, abs_of_nonneg (pow_nonneg hx _)]
  exact hb x x.property

theorem highSource_norm_le_of_raw {T : ℝ} (hT : 1 ≤ T) (h : HighSource T)
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (hs : Summable M)
    (hb : ∀ k, SourceBound T (M k) (fun t => freq (k+1) * rawHigh h k t)) :
    ‖h‖ ≤ ∑' k : ℕ, M k := by
  rw [highSource_norm_eq]
  apply (highSource_summable h).tsum_le_tsum _ hs
  intro k
  apply lowSource_norm_le_of_raw hT (h k) (M k) (hM k)
  simpa only [rawHigh_frequency] using hb k

def packLow {T : ℝ} (hT : 1 ≤ T) (g : ℝ → ℝ) (hg : ContinuousOn g (Ici T))
    (M : ℝ) (_hM : 0 ≤ M) (hb : SourceBound T M g) : LowSource T :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Ray T => (x : ℝ)^3 * g x)
    ((continuous_subtype_val.pow 3).mul hg.domRestrict) M
    (by
      intro x
      have hpos : 0 ≤ (x : ℝ) := le_trans (by linarith : 0 ≤ T) x.property
      change ‖(x : ℝ)^3 * g x‖ ≤ M
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hpos 3)]
      exact hb x x.property)

@[simp] theorem packLow_apply {T : ℝ} (hT : 1 ≤ T) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Ici T)) (M : ℝ) (hM : 0 ≤ M) (hb : SourceBound T M g)
    (x : Ray T) : packLow hT g hg M hM hb x = (x : ℝ)^3 * g x := rfl

theorem packLow_norm_le {T : ℝ} (hT : 1 ≤ T) (g : ℝ → ℝ) (hg : ContinuousOn g (Ici T))
    (M : ℝ) (hM : 0 ≤ M) (hb : SourceBound T M g) : ‖packLow hT g hg M hM hb‖ ≤ M := by
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _

theorem rawLow_packLow {T : ℝ} (hT : 1 ≤ T) (g : ℝ → ℝ) (hg : ContinuousOn g (Ici T))
    (M : ℝ) (hM : 0 ≤ M) (hb : SourceBound T M g) {t : ℝ} (ht : T ≤ t) :
    rawLow (packLow hT g hg M hM hb) t = g t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by linarith : 0 < T) ht
  rw [rawLow, rayPoint_of_mem ht, max_eq_left ht, packLow_apply]
  change t^3 * g t / t^3 = g t
  field_simp

def bundleHigh {T : ℝ} (a : ℕ → LowSource T) (M : ℕ → ℝ) (hs : Summable M)
    (hb : ∀ k, ‖a k‖ ≤ M k) : HighSource T := by
  refine ⟨a, memℓp_gen_iff (by norm_num) |>.mpr ?_⟩
  simpa using hs.of_nonneg_of_le (fun k => norm_nonneg (a k)) hb

@[simp] theorem bundleHigh_apply {T : ℝ} (a : ℕ → LowSource T) (M : ℕ → ℝ) (hs : Summable M)
    (hb : ∀ k, ‖a k‖ ≤ M k) (k : ℕ) : bundleHigh a M hs hb k = a k := rfl

theorem bundleHigh_norm_le {T : ℝ} (a : ℕ → LowSource T) (M : ℕ → ℝ)
    (hs : Summable M) (hb : ∀ k, ‖a k‖ ≤ M k) :
    ‖bundleHigh a M hs hb‖ ≤ ∑' k : ℕ, M k := by
  rw [highSource_norm_eq]
  exact (highSource_summable _).tsum_le_tsum hb hs

def packHigh {T : ℝ} (hT : 1 ≤ T) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k, ContinuousOn (g k) (Ici T)) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (hs : Summable M) (hb : ∀ k, SourceBound T (M k) (fun t => freq (k+1) * g k t)) :
    HighSource T :=
  bundleHigh (fun k => packLow hT (fun t => freq (k+1) * g k t) ((hg k).const_mul _)
    (M k) (hM k) (hb k)) M hs (fun k => packLow_norm_le hT _ _ (M k) (hM k) (hb k))

@[simp] theorem packHigh_apply {T : ℝ} (hT : 1 ≤ T) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k, ContinuousOn (g k) (Ici T)) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (hs : Summable M) (hb : ∀ k, SourceBound T (M k) (fun t => freq (k+1) * g k t))
    (k : ℕ) (x : Ray T) : packHigh hT g hg M hM hs hb k x = (x : ℝ)^3 * (freq (k+1)*g k x) := rfl

theorem packHigh_norm_le {T : ℝ} (hT : 1 ≤ T) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k, ContinuousOn (g k) (Ici T)) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (hs : Summable M) (hb : ∀ k, SourceBound T (M k) (fun t => freq (k+1) * g k t)) :
    ‖packHigh hT g hg M hM hs hb‖ ≤ ∑' k : ℕ, M k :=
  bundleHigh_norm_le _ M hs (fun k => packLow_norm_le hT _ _ (M k) (hM k) (hb k))

theorem rawHigh_packHigh {T : ℝ} (hT : 1 ≤ T) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k, ContinuousOn (g k) (Ici T)) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (hs : Summable M) (hb : ∀ k, SourceBound T (M k) (fun t => freq (k+1) * g k t))
    (k : ℕ) {t : ℝ} (ht : T ≤ t) : rawHigh (packHigh hT g hg M hM hs hb) k t = g k t := by
  unfold rawHigh packHigh
  rw [bundleHigh_apply, rawLow_packLow _ _ _ _ _ _ ht]
  field_simp [(high_freq_pos k).ne']

end HYM092.Cylinder
