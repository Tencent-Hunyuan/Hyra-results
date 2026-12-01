module

public import HYM092.SynthesisEquation
public import HYM092.SynthesisCalculus

/-! Assembly of the actual even, angularly antiperiodic cylinder profile.
The convergence assertions used in the construction follow from the single
summable majorant furnished by the coefficient construction. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder.ModeFamily

private theorem cosine_half_turn (k : ℕ) (θ : ℝ) :
    Real.cos (freq k * (θ+Real.pi)) = - Real.cos (freq k*θ) := by
  have e : freq k*(θ+Real.pi)=(freq k*θ+Real.pi) + (k:ℝ)*(2*Real.pi) := by
    simp only [freq]
    ring
  rw [e,Real.cos_add_nat_mul_two_pi,Real.cos_add_pi]

private theorem series_neg (f : ℕ → ℝ) : series (fun k => -f k) = -series f := by
  simp only [series,tsum_neg]
  ring

theorem fourierJet_even (P : ModeFamily) (t θ : ℝ) :
    (P.fourierJet t (-θ)).val = (P.fourierJet t θ).val := by
  simp only [fourierJet, term, mode, mul_neg, Real.cos_neg]

theorem fourierJet_anti (P : ModeFamily) (t θ : ℝ) :
    (P.fourierJet t (θ+Real.pi)).val = -(P.fourierJet t θ).val := by
  change series (fun k => P.q k t * Real.cos (freq k * (θ+Real.pi))) =
      -series (fun k => P.q k t * Real.cos (freq k * θ))
  simpa only [cosine_half_turn,mul_neg] using
    series_neg (fun k => P.q k t * Real.cos (freq k*θ))

theorem fourierJet_anti_dt (P : ModeFamily) (t θ : ℝ) :
    (P.fourierJet t (θ+Real.pi)).dt = -(P.fourierJet t θ).dt := by
  change series (fun k => P.q₁ k t * Real.cos (freq k * (θ+Real.pi))) =
      -series (fun k => P.q₁ k t * Real.cos (freq k * θ))
  simpa only [cosine_half_turn,mul_neg] using
    series_neg (fun k => P.q₁ k t * Real.cos (freq k*θ))

private theorem control_tail (P : ModeFamily) (c : Partial) {z : ℝ × ℝ} (hz : z ∈ P.strip) :
    |∑' k, P.atMode c (k+1) z| ≤ (∑' k, P.majorant k)/z.1 := by
  have h := tsum_of_norm_bounded (P.summable.hasSum.div_const z.1) (fun k => P.upper_atMode c k hz)
  simpa only [Real.norm_eq_abs] using h

theorem fourierJet_asymptotic (P : ModeFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ t > P.threshold, ∀ θ,
      |(P.fourierJet t θ).val - Real.cos θ| + |(P.fourierJet t θ).da + Real.sin θ|
        + |(P.fourierJet t θ).dt| ≤ C/t := by
  obtain ⟨C,hC,hlow⟩ := P.lowBound
  let M := ∑' k, P.majorant k
  have hM : 0 ≤ M := tsum_nonneg P.majorant_nonneg
  refine ⟨2*C+3*M+1, by positivity, ?_⟩
  intro t ht θ
  have hz : (t,θ) ∈ P.strip := ⟨ht,mem_univ θ⟩
  let R (c : Partial) := ∑' k, P.atMode c (k+1) (t,θ)
  have hR (c : Partial) : |R c| ≤ M/t := P.control_tail c hz
  have hB : |P.q 0 t-1| + |P.q₁ 0 t| ≤ C/t :=
    (le_div_iff₀ (P.tpos ht)).2 (by simpa only [mul_comm t] using hlow t ht)
  have hv : (P.fourierJet t θ).val - Real.cos θ =
      (P.q 0 t-1)*Real.cos θ + R .val := by
    simp only [fourierJet,series,term,mode,R,atMode,freq_zero,one_mul]
    ring
  have ha : (P.fourierJet t θ).da + Real.sin θ =
      (1-P.q 0 t)*Real.sin θ + R .da := by
    simp only [fourierJet,series,term,mode,R,atMode,freq_zero,one_mul]
    ring
  have hd : (P.fourierJet t θ).dt = P.q₁ 0 t * Real.cos θ + R .dt := by
    simp only [fourierJet,series,term,mode,R,atMode,freq_zero,one_mul]
  have mcos (a : ℝ) : |a*Real.cos θ| ≤ |a| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg a)
  have msin (a : ℝ) : |a*Real.sin θ| ≤ |a| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg a)
  rw [hv,ha,hd]
  calc
    _ ≤ 2*(|P.q 0 t-1| + |P.q₁ 0 t|)+3*(M/t) := by
      have a := (abs_add_le ((P.q 0 t-1)*Real.cos θ) (R .val)).trans
        (add_le_add (mcos _) (hR .val))
      have b := (abs_add_le ((1-P.q 0 t)*Real.sin θ) (R .da)).trans
        (add_le_add (msin _) (hR .da))
      have d := (abs_add_le (P.q₁ 0 t*Real.cos θ) (R .dt)).trans
        (add_le_add (mcos _) (hR .dt))
      rw [abs_sub_comm (1:ℝ) (P.q 0 t)] at b
      linarith [abs_nonneg (P.q₁ 0 t)]
    _ ≤ 2*(C/t)+3*(M/t) := by gcongr
    _ = (2*C+3*M)/t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (P.tpos ht).le

theorem fourierJet_smooth (P : ModeFamily) :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => (P.fourierJet z.1 z.2).val) P.strip := by
  have smooth₁ : ContDiffOn ℝ 1 (P.synthesized .dt) P.strip :=
    contDiffOn_of_partials P.strip_open 0 (contDiffOn_zero.mpr (P.continuous_synthesized .dtt))
      (contDiffOn_zero.mpr (P.continuous_synthesized .mixed))
      (fun z hz => P.dt_dtt hz.1 z.2) (fun z hz => P.dt_mixed hz.1 z.2)
  have smooth₂ : ContDiffOn ℝ 1 (P.synthesized .da) P.strip :=
    contDiffOn_of_partials P.strip_open 0 (contDiffOn_zero.mpr (P.continuous_synthesized .mixed))
      (contDiffOn_zero.mpr (P.continuous_synthesized .daa))
      (fun z hz => P.da_mixed hz.1 z.2) (fun z hz => P.da_daa hz.1 z.2)
  exact contDiffOn_of_partials P.strip_open 1 smooth₁ smooth₂
    (fun z hz => P.val_dt hz.1 z.2) (fun z hz => P.val_da hz.1 z.2)


def toProfile (P : ModeFamily) : LocalProfile where
  threshold := P.threshold
  one_lt := P.one_lt
  jet := P.fourierJet
  valid := P.fourierJet_valid
  smooth := P.fourierJet_smooth
  equation := fun _ ht θ => P.fourierJet_equation ht θ
  anti := fun t _ θ => P.fourierJet_anti t θ
  anti_dt := fun t _ θ => P.fourierJet_anti_dt t θ
  asymptotic := P.fourierJet_asymptotic

end HYM092.Cylinder.ModeFamily
