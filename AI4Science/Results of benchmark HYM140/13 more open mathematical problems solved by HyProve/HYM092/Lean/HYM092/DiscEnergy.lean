module

public import HYM092.DiscL2
public import HYM092.ProfileFields
public import HYM092.PolarCalculus
public import HYM092.WeakGradLocal

/-! The singular field has infinite Dirichlet energy on each smaller disk.
On a fixed angular sector its angular derivative is asymptotically large.
The local weak derivative identification is used only on the punctured
open disk, where the field is classical. -/

public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace HYM092.Disc

def energy (P : Cylinder.LocalProfile) (p : Plane) : ℝ :=
  (dx (U P) p)^2 + (dy (U P) p)^2

private theorem angular_bound (P : Cylinder.LocalProfile) {C t θ : ℝ}
    (hasym : ∀ u > P.threshold, ∀ a,
      |(P.jet u a).val - cos a| + |(P.jet u a).da + sin a| + |(P.jet u a).dt| ≤ C / u)
    (ht : P.threshold < t) (hCt : 4*C < t) (h24 : 24 < t)
    (hθ : θ ∈ Ioo (π/6) (π/3)) :
    1 ≤ (Cylinder.physicalA P t θ)^2 := by
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π / 2) ≤ π/6 by linarith [Real.pi_pos])
    (show θ ≤ π/2 by linarith [hθ.2,Real.pi_pos]) hθ.1.le
  rw [Real.sin_pi_div_six] at hsin
  have hpos : 0 < t := by linarith
  have hdiv : C/t ≤ 1/4 := (div_le_iff₀ hpos).2 (by linarith)
  have habs := hasym t ht θ
  have hneg : (P.jet t θ).da ≤ -(1/4) := by
    linarith [abs_nonneg ((P.jet t θ).val-cos θ), abs_nonneg (P.jet t θ).dt,
              le_abs_self ((P.jet t θ).da+sin θ)]
  have hexp := Real.pow_div_factorial_le_exp t hpos.le 3
  norm_num at hexp
  have hp2 : 4 * t^2 ≤ exp t := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ t-24) (sq_nonneg t)]
  have hfactor : 4 ≤ Cylinder.factor t := by
    rw [Cylinder.factor, inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (sq_pos_of_pos hpos)).2 hp2
  have hv : Cylinder.physicalA P t θ ≤ -1 := by
    unfold Cylinder.physicalA
    nlinarith [mul_nonneg (by linarith : 0≤Cylinder.factor t-4)
      (by linarith : 0≤ -(P.jet t θ).da-1/4)]
  nlinarith [mul_nonneg (by linarith : 0≤ -(Cylinder.physicalA P t θ)-1)
    (by linarith : 0≤ -(Cylinder.physicalA P t θ)+1)]

theorem angular_energy_on_strip (P : Cylinder.LocalProfile) {t θ : ℝ} (ht : P.threshold < t)
    (ha : θ ∈ Ioo (-π) π) :
    (Cylinder.physicalA P t θ)^2 ≤ exp (-t)^2 * energy P (Polar.cylPoint t θ) := by
  have hmem : Polar.cylPoint t θ ∈ punctured P := by
    refine ⟨Polar.cylPoint_mem_strip_disk (z := (t,θ)) ⟨ht, ha⟩,?_⟩
    intro h
    change Polar.cylPoint t θ = 0 at h
    have hs := Polar.radius_cylPoint t θ
    rw [h] at hs
    have hpos := Real.exp_pos (-t)
    simp [Polar.radius_eq, ← hs] at hpos
  have hd := ((contDiffOn_u P _ hmem).contDiffAt ((isOpen_punctured P).mem_nhds hmem)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have heq : (fun a => U P (Polar.cylPoint t a)) =ᶠ[𝓝 θ] Cylinder.physical P t := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with s hs
    exact U_cylPoint P t s hs
  have hdr := (Cylinder.physical_hasDerivAt_a P ht θ).congr_of_eventuallyEq heq
  have hl := Polar.angular_energy_le hd
  rw [hdr.deriv] at hl
  exact hl

theorem not_integrable_energy (P : Cylinder.LocalProfile) {T : ℝ} (hT : P.threshold ≤ T) :
    ¬IntegrableOn (energy P) (disk (exp (-T))) := by
  intro hi
  obtain ⟨C,_,hass⟩ := P.asymptotic
  let A := max T (max (4*C) 24)
  let J : Set ℝ := Ioo (π/6) (π/3)
  let D : Set Plane := Ioi A ×ˢ J
  have hTA : T ≤ A := le_max_left _ _
  have hCA : 4*C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h24A : 24 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hJ : J ⊆ Ioo (-π) π := by
    intro x hx; exact ⟨by linarith [hx.1,Real.pi_pos], by linarith [hx.2,Real.pi_pos]⟩
  have hsub : D ⊆ Polar.strip T := Set.prod_mono (Ioi_subset_Ioi hTA) hJ
  have hscalar := ((Polar.integrableOn_disk_iff T _).1 hi).mono_set hsub
  have hone : IntegrableOn (fun _ : Plane => (1:ℝ)) D := by
    refine hscalar.mono' aestronglyMeasurable_const ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun z hz => ?_
    have ht := (hT.trans hTA).trans_lt hz.1
    have hm := angular_bound P hass ht (hCA.trans_lt hz.1) (h24A.trans_lt hz.1) hz.2
    simpa only [norm_one] using hm.trans (angular_energy_on_strip P ht (hJ hz.2))
  have hmass : (volume : Measure Plane) D = ⊤ := by
    change (volume.prod volume) (Ioi A ×ˢ Ioo (π/6) (π/3)) = ⊤
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioo, ENNReal.top_mul]
    have hlt : π/6 < π/3 := by linarith [Real.pi_pos]
    simp [hlt]
  simp [integrableOn_const_iff, hmass] at hone

theorem inner_no_weakGrad (P : Cylinder.LocalProfile) {R : ℝ} (hpos : 0 < R)
    (hlt : R ≤ exp (-P.threshold)) :
    ¬∃ g : Plane → Plane,
      MemLp (fun x => (g x).1) 2 (volume.restrict (disk R)) ∧
      MemLp (fun x => (g x).2) 2 (volume.restrict (disk R)) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ disk R →
        (∫ x in disk R, U P x * dx φ x) = -(∫ x in disk R, (g x).1 * φ x) ∧
        (∫ x in disk R, U P x * dy φ x) = -(∫ x in disk R, (g x).2 * φ x) := by
  rintro ⟨g,hx,hy,hweak⟩
  let Ω := disk R \ {0}
  have hΩ : IsOpen Ω := (isOpen_lt Polar.continuous_radius continuous_const).sdiff isClosed_singleton
  have hsub : Ω ⊆ disk R := sdiff_subset
  have hinner : Ω ⊆ punctured P := fun _ hp => ⟨lt_of_lt_of_le hp.1 hlt,hp.2⟩
  let _ : IsFiniteMeasure ((volume : Measure Plane).restrict (disk R)) :=
    ⟨by simpa using disk_finite R⟩
  have hix : IntegrableOn (fun x => (g x).1) (disk R) (volume : Measure Plane) :=
    hx.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hiy : IntegrableOn (fun x => (g x).2) (disk R) (volume : Measure Plane) :=
    hy.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have theX := identify_weak_direction hΩ (Polar.measurableSet_disk _) hsub
    ((contDiffOn_u P).mono hinner)
    ((hix.mono_set hsub).locallyIntegrableOn)
    ((1,0):Plane) (fun f hf hc hs => (hweak f hf hc (hs.trans hsub)).1)
  have theY := identify_weak_direction hΩ (Polar.measurableSet_disk _) hsub
    ((contDiffOn_u P).mono hinner)
    ((hiy.mono_set hsub).locallyIntegrableOn)
    ((0,1):Plane) (fun f hf hc hs => (hweak f hf hc (hs.trans hsub)).2)
  have heq : (fun x => (g x).1^2+(g x).2^2) =ᵐ[volume.restrict (disk R)] energy P := by
    apply (ae_restrict_iff' (Polar.measurableSet_disk R)).2
    filter_upwards [theX,theY,(volume : Measure Plane).ae_ne (0:Plane)] with x he1 he2 h0 hxR
    have hin : x ∈ Ω := ⟨hxR,h0⟩
    simp only [energy,dx,dy,he1 hin,he2 hin]
  have henergy : IntegrableOn (energy P) (disk R) := (hx.integrable_sq.add hy.integrable_sq).congr heq
  have heR : R = exp (-(-log R)) := by rw [neg_neg, Real.exp_log hpos]
  have hT : P.threshold ≤ -log R := by
    conv_lhs at hlt => rw [← Real.exp_log hpos]
    have := Real.exp_le_exp.mp hlt; linarith
  apply not_integrable_energy P hT
  simpa only [← heR] using henergy

end HYM092.Disc
