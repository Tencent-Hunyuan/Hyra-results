module

public import HYM092.SynthesisRegularity
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Absolute summability justifies the two index shifts in the cylinder
equation. The mode of index zero receives both of the downwards couplings. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder.ModeFamily

@[simp] theorem freq_zero : freq 0 = 1 := by norm_num [freq]

theorem freq_succ (k : ℕ) : freq (k+1) = freq k + 2 := by
  simp [freq]
  ring

theorem freq_succ_down (k : ℕ) : freq (k+1)-2 = freq k := by rw [freq_succ]; ring

private theorem supp_sum (P : ModeFamily) {t : ℝ} (ht : P.threshold < t)
    (f : ℕ → ℝ) (h : ∀ k, |f (k+1)| ≤ P.majorant k/t) : Summable f :=
  (summable_nat_add_iff 1).1 (P.summable.of_norm_bounded (fun k => by
    rw [Real.norm_eq_abs]
    exact (h k).trans (P.majorant_div_le k ht)))

private theorem hasSum_atMode (P : ModeFamily) {z : ℝ × ℝ} (hz : z ∈ P.strip) (c : Partial) :
    HasSum (fun k => P.atMode c k z) (P.synthesized c z) := by
  have h := P.supp_sum hz.1 (fun k => P.atMode c k z)
    (fun k => by simpa only [Real.norm_eq_abs] using P.upper_atMode c k hz)
  simpa only [synthesized, series_eq_tsum h] using h.hasSum

private theorem summable_blocks (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) :
    Summable (fun k => diagTerm t (freq k) (P.q k t) (P.q₁ k t) (P.q₂ k t)) ∧
    Summable (fun k => downTerm t (freq k) (P.q k t) (P.q₁ k t)) ∧
    Summable (fun k => upTerm t (freq k) (P.q k t) (P.q₁ k t)) := by
  have a := P.supp_sum ht (fun k => P.q k t) (fun k => (P.coeff_bounds k ht).1)
  have b := P.supp_sum ht (fun k => P.q₁ k t) (fun k => (P.coeff_bounds k ht).2.2.2.1)
  have c := P.supp_sum ht (fun k => P.q₂ k t) (fun k => (P.coeff_bounds k ht).2.2.2.2.2)
  have na := P.supp_sum ht (fun k => freq k * P.q k t) (fun k => by
    simpa only [abs_mul,abs_of_nonneg (freq_nonneg _)] using (P.coeff_bounds k ht).2.1)
  have nna := P.supp_sum ht (fun k => freq k^2 * P.q k t) (fun k => by
    simpa only [abs_mul,abs_of_nonneg (sq_nonneg (freq _))] using (P.coeff_bounds k ht).2.2.1)
  have h := ((b.add a).mul_left 4).div_const t
  constructor
  · have hd := ((((c.add (b.mul_left 2)).add (a.sub nna)).sub h).add ((a.mul_left 6).div_const (t^2)))
    apply hd.congr
    intro k
    dsimp [diagTerm]
    ring
  constructor
  · apply (h.sub (((a.mul_left 8).add (na.mul_left 2)).div_const (t^2))).congr
    intro k
    dsimp [downTerm]
    ring
  · apply (h.add (((na.mul_left 2).sub (a.mul_left 8)).div_const (t^2))).congr
    intro k
    dsimp [upTerm]
    ring

private theorem with_cos {f : ℕ → ℝ} (hf : Summable f) (θ : ℕ → ℝ) :
    Summable (fun k => f k * Real.cos (θ k)) := by
  apply hf.norm.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (θ k)) (abs_nonneg (f k))

private theorem regroup {a d u : ℕ → ℝ} (ha : Summable a) (hd : Summable d)
    (hu : Summable u) (h0 : a 0 + d 0 + d 1 = 0)
    (hn : ∀ k, a (k+1) + u k + d (k+2) = 0) :
    (∑' k, (a k + d k + u k)) = 0 := by
  have hA := (summable_nat_add_iff 1).2 ha
  have hD := (summable_nat_add_iff 1).2 hd
  have hDD := (summable_nat_add_iff 2).2 hd
  have hsum : (∑' k, a (k+1)) + (∑' k, u k) + ∑' k, d (k+2) = 0 := by
    rw [← Summable.tsum_add hA hu, ← Summable.tsum_add (hA.add hu) hDD]
    simp [hn]
  have hds : (∑' k, d (k+1)) = d 1 + ∑' k, d (k+2) := hD.tsum_eq_zero_add
  rw [Summable.tsum_add (ha.add hd) hu, Summable.tsum_add ha hd]
  linarith [ha.tsum_eq_zero_add, hd.tsum_eq_zero_add]

theorem fourierJet_equation (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    op t θ (P.fourierJet t θ) = 0 := by
  have hz : (t,θ) ∈ P.strip := ⟨ht, mem_univ θ⟩
  have hv := P.hasSum_atMode hz .val
  have hdt := P.hasSum_atMode hz .dt
  have hsum : HasSum (fun k => op t θ (P.term k t θ)) (op t θ (P.fourierJet t θ)) :=
    (((((P.hasSum_atMode hz .dtt).add (P.hasSum_atMode hz .daa)).add
      (hdt.mul_left (2*(1-2/t)))).add (hv.mul_left (1-4/t+6/t^2))).add
      ((hdt.add (hv.mul_left (1-2/t))).mul_left (8*Real.cos (2*θ)/t))).add
      ((P.hasSum_atMode hz .da).mul_left (4*Real.sin (2*θ)/t^2))
  let A k := diagTerm t (freq k) (P.q k t) (P.q₁ k t) (P.q₂ k t) * Real.cos (freq k * θ)
  let D k := downTerm t (freq k) (P.q k t) (P.q₁ k t) * Real.cos ((freq k-2)*θ)
  let U k := upTerm t (freq k) (P.q k t) (P.q₁ k t) * Real.cos ((freq k+2)*θ)
  have he (k : ℕ) : op t θ (P.term k t θ) = A k + D k + U k :=
    op_mode .. 
  obtain ⟨hd,hl,hu⟩ := P.summable_blocks ht
  have h0 : A 0 + D 0 + D 1 = 0 := by
    simp only [A,D,freq_zero,show freq 1 = 3 by norm_num [freq]]
    norm_num only [show (1:ℝ)-2 = -1 by norm_num,show (3:ℝ)-2 = 1 by norm_num,
      neg_one_mul,Real.cos_neg,one_mul]
    rw [← add_mul,← add_mul,P.eqn₀ t ht,zero_mul]
  have h1 (k : ℕ) : A (k+1) + U k + D (k+2) = 0 := by
    have hs : freq (k+2)-2=freq (k+1) := freq_succ_down (k+1)
    simp only [A,U,D,← freq_succ k,hs]
    rw [← add_mul,← add_mul,P.eqnSucc k t ht,zero_mul]
  rw [← hsum.tsum_eq]
  simp only [he]
  exact regroup (a := A) (d := D) (u := U)
    (with_cos hd (fun k => freq k*θ)) (with_cos hl (fun k => (freq k-2)*θ))
    (with_cos hu (fun k => (freq k+2)*θ)) h0 h1

end HYM092.Cylinder.ModeFamily
