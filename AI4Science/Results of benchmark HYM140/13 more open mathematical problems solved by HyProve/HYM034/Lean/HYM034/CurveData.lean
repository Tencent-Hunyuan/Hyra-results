module

public import HYM034.Foundation.Proofs.RationalIterationData

@[expose] public section

/-! Fourier data for a parameterized planar map. The curve, derivative,
defect and correction use the coefficient storage of the ordinary case. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HYM034.Foundation HYM034.Foundation.Construction HYM034.Foundation.Construction.RationalCurveData
namespace HYM034.KAM
variable {F : Plane → Plane}

structure Valid (F : Plane → Plane) (d : RationalCurveData) (s ξ : ℝ) : Prop where
  ha : WeightedFourierSummable s d.a
  hb : WeightedFourierSummable s d.b
  hva : WeightedFourierSummable s d.va
  hvb : WeightedFourierSummable s d.vb
  hea : WeightedFourierSummable s d.ea
  heb : WeightedFourierSummable s d.eb
  har : RealFourierCoefficients d.a
  hbr : RealFourierCoefficients d.b
  hvar : RealFourierCoefficients d.va
  hvbr : RealFourierCoefficients d.vb
  hear : RealFourierCoefficients d.ea
  hebr : RealFourierCoefficients d.eb
  derivative : ∀ x, HasDerivAt d.curve (planeFourierSeries d.va d.vb x) x
  defect : ∀ x, curveDefect F d.curve ξ x = planeFourierSeries d.ea d.eb x

theorem Valid.mono {d : RationalCurveData} {s t ξ : ℝ} (h : Valid F d t ξ) (hst : s ≤ t) :
    Valid F d s ξ where
  ha := weightedFourierSummable_mono hst h.ha
  hb := weightedFourierSummable_mono hst h.hb
  hva := weightedFourierSummable_mono hst h.hva
  hvb := weightedFourierSummable_mono hst h.hvb
  hea := weightedFourierSummable_mono hst h.hea
  heb := weightedFourierSummable_mono hst h.heb
  har := h.har
  hbr := h.hbr
  hvar := h.hvar
  hvbr := h.hvbr
  hear := h.hear
  hebr := h.hebr
  derivative := h.derivative
  defect := h.defect


theorem corrected_valid {d : RationalCurveData} {s δ ξ : ℝ} {p q f g : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ) (hd : Valid F d (s + δ) ξ)
    (hp : WeightedFourierSummable (s + δ) p) (hq : WeightedFourierSummable (s + δ) q)
    (hpr : RealFourierCoefficients p) (hqr : RealFourierCoefficients q)
    (hf : WeightedFourierSummable s f) (hg : WeightedFourierSummable s g)
    (hfr : RealFourierCoefficients f) (hgr : RealFourierCoefficients g)
    (hnew : ∀ x, planeFourierSeries f g x = curveDefect F (d.corrected p q f g).curve ξ x) :
    Valid F (d.corrected p q f g) s ξ := by
  have hds := hd.mono (show s ≤ s + δ by linarith)
  have hps := weightedFourierSummable_mono (show s ≤ s + δ by linarith) hp
  have hqs := weightedFourierSummable_mono (show s ≤ s + δ by linarith) hq
  have hdp := weightedFourierSummable_derivative 1 hδ hp
  have hdq := weightedFourierSummable_derivative 1 hδ hq
  refine ⟨weightedFourierSummable_add hds.ha hps, weightedFourierSummable_add hds.hb hqs,
    weightedFourierSummable_add hds.hva hdp, weightedFourierSummable_add hds.hvb hdq,
    hf, hg, realFourierCoefficients_add hd.har hpr, realFourierCoefficients_add hd.hbr hqr,
    realFourierCoefficients_add hd.hvar (realFourierCoefficients_derivative hpr 1),
    realFourierCoefficients_add hd.hvbr (realFourierCoefficients_derivative hqr 1),
    hfr, hgr, ?_, fun x => (hnew x).symm⟩
  intro x
  rw [corrected_curve hs.le hds.ha hds.hb hps hqs]
  have h := (hd.derivative x).add (planeFourierSeries_hasDerivAt (add_pos hs hδ) hp hq x)
  have he := planeFourierSeries_add hs.le hds.hva hds.hvb hdp hdq x
  exact he ▸ h


theorem curveDistance_triangle {d e f : RationalCurveData} {s ξ : ℝ}
    (hd : Valid F d s ξ) (he : Valid F e s ξ) (hf : Valid F f s ξ) :
    curveDistance s d f ≤ curveDistance s d e + curveDistance s e f :=
  fourier_maxNorm_sub_triangle hd.ha hd.hb he.ha he.hb hf.ha hf.hb

theorem tangentDistance_triangle {d e f : RationalCurveData} {s ξ : ℝ}
    (hd : Valid F d s ξ) (he : Valid F e s ξ) (hf : Valid F f s ξ) :
    tangentDistance s d f ≤ tangentDistance s d e + tangentDistance s e f :=
  fourier_maxNorm_sub_triangle hd.hva hd.hvb he.hva he.hvb hf.hva hf.hvb

end HYM034.KAM
