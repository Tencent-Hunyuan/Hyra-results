module

public import HYM034.Foundation.Proofs.RationalNeighborhood
public import HYM034.Foundation.Proofs.RationalIterationData

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction
namespace RationalCurveData

structure Safe (d : RationalCurveData) (s ξ c G L τ : ℝ) : Prop where
  hW : fourierNorm s (localWFourier d.a d.b) ≤ 1 / 4
  hQ : fourierNorm s (localQFourier d.a d.b) ≤ 1 / 4
  hden : fourierNorm s (tangentSquareRemainder c d.va d.vb) < c
  hG : analyticFrameBound s c d.va d.vb ≤ G
  hL : fourierNorm s (rationalCurveShearCoeff ξ c d.a d.b d.va d.vb) ≤ L
  hmean : τ ≤ ‖rationalCurveShearCoeff ξ c d.a d.b d.va d.vb 0‖

/-- Margins measured only at the reference curve. -/
structure Margins (d : RationalCurveData) (s ξ c γ N E H L τ : ℝ) : Prop where
  hW : fourierNorm s (localWFourier d.a d.b) + 2 * E ≤ 1 / 4
  hQ : fourierNorm s (localQFourier d.a d.b) + 7 * E ≤ 1 / 4
  hva : fourierNorm s d.va + H ≤ N
  hvb : fourierNorm s d.vb + H ≤ N
  hgap : γ + 4 * N * H ≤ c - fourierNorm s (tangentSquareRemainder c d.va d.vb)
  hL : fourierNorm s (rationalCurveShearCoeff ξ c d.a d.b d.va d.vb) +
    shearPerturbationBound N γ E H ≤ L
  hmean : τ + shearPerturbationBound N γ E H ≤
    ‖rationalCurveShearCoeff ξ c d.a d.b d.va d.vb 0‖

theorem Margins.mono {d : RationalCurveData} {s t ξ c γ N E H L τ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hc : 0 < c) (hγ : 0 < γ)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hd : d.Valid t ξ) (hm : d.Margins t ξ c γ N E H L τ) :
    d.Margins s ξ c γ N E H L τ := by
  have ht := hs.trans hst
  have hw : fourierNorm t (localWFourier d.a d.b) ≤ 1 / 2 := by linarith [hm.hW]
  have hq : fourierNorm t (localQFourier d.a d.b) ≤ 1 / 2 := by linarith [hm.hQ]
  have hden : fourierNorm t (tangentSquareRemainder c d.va d.vb) < c := by
    nlinarith [hm.hgap]
  have hqc := (localQFourier_properties ht hd.ha hd.hb hd.har hd.hbr (by linarith)).2.2.1
  have hsc := (rationalCurveShearCoeff_properties (ξ := ξ) ht hc hd.ha hd.hb hd.hva hd.hvb
    hd.har hd.hbr hd.hvar hd.hvbr hw hq hden).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm.hmean⟩
  · exact (add_le_add (fourierNorm_mono hst (weightedFourierSummable_sub hd.hb hd.ha)) le_rfl).trans hm.hW
  · exact (add_le_add (fourierNorm_mono hst hqc) le_rfl).trans hm.hQ
  · exact (add_le_add (fourierNorm_mono hst hd.hva) le_rfl).trans hm.hva
  · exact (add_le_add (fourierNorm_mono hst hd.hvb) le_rfl).trans hm.hvb
  · have h := fourierNorm_mono hst (weightedFourierSummable_tangentSquareRemainder ht hd.hva hd.hvb c)
    linarith [hm.hgap]
  · exact (add_le_add (fourierNorm_mono hst hsc) le_rfl).trans hm.hL

theorem safe_of_close {d e : RationalCurveData} {s ξ c γ N E H L τ : ℝ}
    (hs : 0 ≤ s) (hc : 0 < c) (hγ : 0 < γ)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hd : d.Valid s ξ) (he : e.Valid s ξ)
    (hm : d.Margins s ξ c γ N E H L τ)
    (hcurve : curveDistance s e d ≤ E) (htangent : tangentDistance s e d ≤ H) :
    e.Safe s ξ c (N * (1 + γ⁻¹)) L τ := by
  obtain ⟨hW, hQ, _, _, hgap, hG, hL, hmean⟩ := rational_neighborhood_bounds
    hs hc hγ hN hE hH hd.ha hd.hb he.ha he.hb hd.hva hd.hvb he.hva he.hvb
    hd.har hd.hbr he.har he.hbr hd.hvar hd.hvbr he.hvar he.hvbr
    ((le_max_left _ _).trans hcurve) ((le_max_right _ _).trans hcurve)
    ((le_max_left _ _).trans htangent) ((le_max_right _ _).trans htangent)
    hm.hW hm.hQ hm.hva hm.hvb hm.hgap hm.hL hm.hmean
  exact ⟨hW, hQ, by linarith, hG, hL, hmean⟩

theorem curveDistance_mono {d e : RationalCurveData} {s t ξ : ℝ}
    (hst : s ≤ t) (hd : d.Valid t ξ) (he : e.Valid t ξ) :
    curveDistance s d e ≤ curveDistance t d e :=
  max_le_max (fourierNorm_mono hst (weightedFourierSummable_sub hd.ha he.ha))
    (fourierNorm_mono hst (weightedFourierSummable_sub hd.hb he.hb))

theorem tangentDistance_mono {d e : RationalCurveData} {s t ξ : ℝ}
    (hst : s ≤ t) (hd : d.Valid t ξ) (he : e.Valid t ξ) :
    tangentDistance s d e ≤ tangentDistance t d e :=
  max_le_max (fourierNorm_mono hst (weightedFourierSummable_sub hd.hva he.hva))
    (fourierNorm_mono hst (weightedFourierSummable_sub hd.hvb he.hvb))

end RationalCurveData
end HYM034.Foundation.Construction
