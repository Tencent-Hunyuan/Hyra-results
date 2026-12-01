module

public import HYM034.Stability

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HYM034.Foundation HYM034.Foundation.Construction HYM034.Foundation.Construction.RationalCurveData
namespace HYM034.KAM

theorem iteration_step {F : Plane → Plane} {ρMap M : ℝ} (model : MapBounds F ρMap M) {ξ C s δ c G L τ ε : ℝ} {k : ℕ}
    {d : RationalCurveData}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hc : 0 < c) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hd : Valid F d (s + 3 * δ) ξ)
    (hK : max (fourierNorm (s+3*δ) d.a) (fourierNorm (s+3*δ) d.b) ≤ ρMap/2)
    (hden : fourierNorm (s + 3 * δ) (tangentSquareRemainder c d.va d.vb) < c)
    (hG : analyticFrameBound (s + 3 * δ) c d.va d.vb ≤ G)
    (hL : fourierNorm (s + 3 * δ) (shearCoeff F ξ d.a d.b d.va d.vb) ≤ L)
    (hmean : τ ≤ ‖shearCoeff F ξ d.a d.b d.va d.vb 0‖)
    (hbound : d.errorSize (s + 3 * δ) ≤ ε)
    (hsmall : 2 * G * fourierDerivativeBound 1 (2 * δ) * ε ≤ 1 / 2)
    (hsize : kamCorrectionBound C δ k G L τ * ε ≤ ρMap/2) :
    ∃ (e : RationalCurveData) (p q : ℤ → ℂ),
      Valid F e s ξ ∧
      WeightedFourierSummable (s + δ) p ∧ WeightedFourierSummable (s + δ) q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      (∀ x, e.curve x = d.curve x + planeFourierSeries p q x) ∧
      max (fourierNorm (s + δ) p) (fourierNorm (s + δ) q) ≤ kamCorrectionBound C δ k G L τ * ε ∧
      curveDistance s e d ≤ kamCorrectionBound C δ k G L τ * ε ∧
      tangentDistance s e d ≤ fourierDerivativeBound 1 δ * (kamCorrectionBound C δ k G L τ * ε) ∧
      e.errorSize s ≤ (1+M) * kamErrorBound C δ k G L τ * ε ^ 2 := by
  have hsplit : (s + δ) + 2 * δ = s + 3 * δ := by ring
  have hd' : Valid F d ((s + δ) + 2 * δ) ξ := hsplit.symm ▸ hd
  have hK' : max (fourierNorm ((s+δ)+2*δ) d.a) (fourierNorm ((s+δ)+2*δ) d.b) ≤ ρMap/2 := hsplit.symm ▸ hK
  have hden' : fourierNorm ((s + δ) + 2 * δ) (tangentSquareRemainder c d.va d.vb) < c := hsplit.symm ▸ hden
  have hG' : analyticFrameBound ((s + δ) + 2 * δ) c d.va d.vb ≤ G := hsplit.symm ▸ hG
  have hL' : fourierNorm ((s + δ) + 2 * δ) (shearCoeff F ξ d.a d.b d.va d.vb) ≤ L := hsplit.symm ▸ hL
  have hbound' : d.errorSize ((s + δ) + 2 * δ) ≤ ε := hsplit.symm ▸ hbound
  obtain ⟨p, q, f, g, hp, hq, hpr, hqr, hf, hg, hfr, hgr, hpq, hnew, hnorm⟩ :=
    projected_newton_step model hC hB hk (add_pos hs hδ) hδ hc hτ hε
      hd'.ha hd'.hb hd'.hva hd'.hvb hd'.hea hd'.heb
      hd.har hd.hbr hd.hvar hd.hvbr hd.hear hd.hebr
      hK' hden' hG' hL' hmean hd.derivative hd.defect hbound' hsmall hsize
  let e := d.corrected p q f g
  have hdmid : Valid F d (s + δ) ξ := hd.mono (by linarith)
  have hsmid : s ≤ s + δ := by linarith
  have he : Valid F e s ξ := corrected_valid hs hδ hdmid hp hq hpr hqr
    (weightedFourierSummable_mono hsmid hf) (weightedFourierSummable_mono hsmid hg) hfr hgr hnew
  refine ⟨e, p, q, he, hp, hq, hpr, hqr, ?_, hpq, ?_, ?_, ?_⟩
  · intro x
    exact congrFun (corrected_curve (add_pos hs hδ).le hdmid.ha hdmid.hb hp hq) x
  · rw [corrected_distance]
    exact (max_le_max (fourierNorm_mono hsmid hp) (fourierNorm_mono hsmid hq)).trans hpq
  · rw [corrected_tangent_distance]
    exact (fourier_derivative_norm_max hδ hp hq 1).trans
      (mul_le_mul_of_nonneg_left hpq (by dsimp [fourierDerivativeBound]; positivity))
  · exact (max_le_max (fourierNorm_mono hsmid hf) (fourierNorm_mono hsmid hg)).trans hnorm

theorem curveDistance_mono {F : Plane → Plane} {d e : RationalCurveData} {s t ξ : ℝ}
    (hst : s ≤ t) (hd : Valid F d t ξ) (he : Valid F e t ξ) :
    curveDistance s d e ≤ curveDistance t d e :=
  max_le_max (fourierNorm_mono hst (weightedFourierSummable_sub hd.ha he.ha))
    (fourierNorm_mono hst (weightedFourierSummable_sub hd.hb he.hb))

theorem tangentDistance_mono {F : Plane → Plane} {d e : RationalCurveData} {s t ξ : ℝ}
    (hst : s ≤ t) (hd : Valid F d t ξ) (he : Valid F e t ξ) :
    tangentDistance s d e ≤ tangentDistance t d e :=
  max_le_max (fourierNorm_mono hst (weightedFourierSummable_sub hd.hva he.hva))
    (fourierNorm_mono hst (weightedFourierSummable_sub hd.hvb he.hvb))



theorem iteration_exists {F : Plane → Plane} {ρMap M : ℝ} (model : MapBounds F ρMap M) {ξ C c γ N E H L τ : ℝ} {k : ℕ}
    {r δ ε U V : ℕ → ℝ} {d₀ : RationalCurveData}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hc : 0 < c) (hτ : 0 < τ)
    (hr : ∀ n, 0 < r n) (hδ : ∀ n, 0 < δ n)
    (hstrip : ∀ n, r n = r (n + 1) + 3 * δ n)
    (hε : ∀ n, 0 ≤ ε n) (hU₀ : 0 ≤ U 0) (hV₀ : 0 ≤ V 0)
    (hU : ∀ n, U n ≤ E) (hV : ∀ n, V n ≤ H)
    (hUstep : ∀ n, U n + kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n ≤ U (n + 1))
    (hVstep : ∀ n, V n + fourierDerivativeBound 1 (δ n) *
      (kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n) ≤ V (n + 1))
    (hεstep : ∀ n, (1+M) * kamErrorBound C (δ n) k (N * (1 + γ⁻¹)) L τ * (ε n) ^ 2 ≤ ε (n + 1))
    (hsmall : ∀ n, 2 * (N * (1 + γ⁻¹)) * fourierDerivativeBound 1 (2 * δ n) * ε n ≤ 1 / 2)
    (hsize : ∀ n, kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n ≤ ρMap/2)
    (hd₀ : Valid F d₀ (r 0) ξ)
    (hm : Stable F ρMap d₀ (r 0) ξ c (N*(1+γ⁻¹)) E H L τ)
    (herr₀ : d₀.errorSize (r 0) ≤ ε 0) :
    ∃ d : ℕ → RationalCurveData, d 0 = d₀ ∧ ∀ n,
      Valid F (d n) (r n) ξ ∧
      curveDistance (r n) (d n) d₀ ≤ U n ∧
      tangentDistance (r n) (d n) d₀ ≤ V n ∧
      (d n).errorSize (r n) ≤ ε n ∧
      ∃ p q : ℤ → ℂ,
        WeightedFourierSummable (r (n + 1) + δ n) p ∧
        WeightedFourierSummable (r (n + 1) + δ n) q ∧
        RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
        (∀ x, (d (n + 1)).curve x = (d n).curve x + planeFourierSeries p q x) ∧
        max (fourierNorm (r (n + 1) + δ n) p) (fourierNorm (r (n + 1) + δ n) q) ≤
          kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n := by
  have hrdec : Antitone r := antitone_nat_of_succ_le fun n => by rw [hstrip n]; linarith [hδ n]
  have hr₀ (n : ℕ) : r n ≤ r 0 := hrdec (Nat.zero_le n)
  let P : ℕ → RationalCurveData → Prop := fun n d =>
    Valid F d (r n) ξ ∧ curveDistance (r n) d d₀ ≤ U n ∧
      tangentDistance (r n) d d₀ ≤ V n ∧ d.errorSize (r n) ≤ ε n
  let R : ℕ → RationalCurveData → RationalCurveData → Prop := fun n d e =>
    ∃ p q : ℤ → ℂ,
      WeightedFourierSummable (r (n + 1) + δ n) p ∧
      WeightedFourierSummable (r (n + 1) + δ n) q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      (∀ x, e.curve x = d.curve x + planeFourierSeries p q x) ∧
      max (fourierNorm (r (n + 1) + δ n) p) (fourierNorm (r (n + 1) + δ n) q) ≤
        kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n
  have hP₀ : P 0 d₀ := by
    refine ⟨hd₀, ?_, ?_, herr₀⟩
    · simpa [curveDistance, fourierNorm, fourierWeight] using hU₀
    · simpa [tangentDistance, fourierNorm, fourierWeight] using hV₀
  have step : ∀ n d, P n d → ∃ e, P (n + 1) e ∧ R n d e := by
    intro n d hd
    obtain ⟨hd, hu, hv, herr⟩ := hd
    have hbase := hd₀.mono (hr₀ n)
    have hsafe := hm (r n) (hr n) (hr₀ n) d hd (hu.trans (hU n)) (hv.trans (hV n))
    have hd' : Valid F d (r (n + 1) + 3 * δ n) ξ := hstrip n ▸ hd
    have hK' : max (fourierNorm (r (n+1)+3*δ n) d.a) (fourierNorm (r (n+1)+3*δ n) d.b) ≤ ρMap/2 := hstrip n ▸ hsafe.domain
    have hden' : fourierNorm (r (n + 1) + 3 * δ n) (tangentSquareRemainder c d.va d.vb) < c := hstrip n ▸ hsafe.den
    have hg' : analyticFrameBound (r (n + 1) + 3 * δ n) c d.va d.vb ≤ N * (1 + γ⁻¹) := hstrip n ▸ hsafe.frame
    have hl' : fourierNorm (r (n + 1) + 3 * δ n) (shearCoeff F ξ d.a d.b d.va d.vb) ≤ L := hstrip n ▸ hsafe.shear
    have herr' : d.errorSize (r (n + 1) + 3 * δ n) ≤ ε n := hstrip n ▸ herr
    obtain ⟨e, p, q, he, hp, hq, hpr, hqr, hcurve, hpq, heU, heV, heε⟩ :=
      iteration_step model hC hB hk (hr (n + 1)) (hδ n) hc hτ (hε n)
        hd' hK' hden' hg' hl' hsafe.mean herr' (hsmall n) (hsize n)
    have hrd : r (n + 1) ≤ r n := hrdec (Nat.le_succ n)
    have hdsmall := hd.mono hrd
    have hbaseSmall := hbase.mono hrd
    refine ⟨e, ⟨he, ?_, ?_, heε.trans (hεstep n)⟩, p, q, hp, hq, hpr, hqr, hcurve, hpq⟩
    · calc
        curveDistance (r (n + 1)) e d₀ ≤
            curveDistance (r (n + 1)) e d + curveDistance (r (n + 1)) d d₀ :=
          curveDistance_triangle he hdsmall hbaseSmall
        _ ≤ kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n + U n :=
          add_le_add heU ((curveDistance_mono hrd hd hbase).trans hu)
        _ ≤ U (n + 1) := by linarith [hUstep n]
    · calc
        tangentDistance (r (n + 1)) e d₀ ≤
            tangentDistance (r (n + 1)) e d + tangentDistance (r (n + 1)) d d₀ :=
          tangentDistance_triangle he hdsmall hbaseSmall
        _ ≤ fourierDerivativeBound 1 (δ n) *
            (kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n) + V n :=
          add_le_add heV ((tangentDistance_mono hrd hd hbase).trans hv)
        _ ≤ V (n + 1) := by linarith [hVstep n]
  let next : (n : ℕ) → {d // P n d} → {e // P (n + 1) e} := fun n d =>
    ⟨Classical.choose (step n d.val d.property), (Classical.choose_spec (step n d.val d.property)).1⟩
  let seq : (n : ℕ) → {d // P n d} := Nat.rec ⟨d₀, hP₀⟩ next
  refine ⟨fun n => (seq n).val, rfl, ?_⟩
  intro n
  obtain ⟨ha, hb, hc', hd⟩ := (seq n).property
  exact ⟨ha, hb, hc', hd, (Classical.choose_spec (step n (seq n).val (seq n).property)).2⟩

end HYM034.KAM
