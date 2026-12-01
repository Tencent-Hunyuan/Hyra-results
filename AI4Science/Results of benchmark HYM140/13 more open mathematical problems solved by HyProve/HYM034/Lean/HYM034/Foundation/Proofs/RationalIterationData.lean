module

public import HYM034.Foundation.Proofs.RationalProjectedStep
public import HYM034.Foundation.Proofs.FourierTriangle

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

/-- Fourier coefficients of an actual curve, its derivative, and its defect. -/
structure RationalCurveData where
  a : ℤ → ℂ
  b : ℤ → ℂ
  va : ℤ → ℂ
  vb : ℤ → ℂ
  ea : ℤ → ℂ
  eb : ℤ → ℂ

namespace RationalCurveData

def curve (d : RationalCurveData) : ℝ → Plane := planeFourierSeries d.a d.b

structure Valid (d : RationalCurveData) (s ξ : ℝ) : Prop where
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
  defect : ∀ x, curveDefect localT d.curve ξ x = planeFourierSeries d.ea d.eb x

theorem Valid.mono {d : RationalCurveData} {s t ξ : ℝ} (h : d.Valid t ξ) (hst : s ≤ t) :
    d.Valid s ξ where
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

def errorSize (s : ℝ) (d : RationalCurveData) : ℝ := max (fourierNorm s d.ea) (fourierNorm s d.eb)

def curveDistance (s : ℝ) (d e : RationalCurveData) : ℝ :=
  max (fourierNorm s (fun k => d.a k - e.a k)) (fourierNorm s (fun k => d.b k - e.b k))

def tangentDistance (s : ℝ) (d e : RationalCurveData) : ℝ :=
  max (fourierNorm s (fun k => d.va k - e.va k)) (fourierNorm s (fun k => d.vb k - e.vb k))

def corrected (d : RationalCurveData) (p q f g : ℤ → ℂ) : RationalCurveData where
  a := fun k => d.a k + p k
  b := fun k => d.b k + q k
  va := fun k => d.va k + fourierDerivativeCoeff 1 p k
  vb := fun k => d.vb k + fourierDerivativeCoeff 1 q k
  ea := f
  eb := g

theorem corrected_curve {d : RationalCurveData} {s : ℝ} {p q f g : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s d.a) (hb : WeightedFourierSummable s d.b)
    (hp : WeightedFourierSummable s p) (hq : WeightedFourierSummable s q) :
    (d.corrected p q f g).curve = fun x => d.curve x + planeFourierSeries p q x := by
  funext x
  exact planeFourierSeries_add hs ha hb hp hq x

theorem corrected_valid {d : RationalCurveData} {s δ ξ : ℝ} {p q f g : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ) (hd : d.Valid (s + δ) ξ)
    (hp : WeightedFourierSummable (s + δ) p) (hq : WeightedFourierSummable (s + δ) q)
    (hpr : RealFourierCoefficients p) (hqr : RealFourierCoefficients q)
    (hf : WeightedFourierSummable s f) (hg : WeightedFourierSummable s g)
    (hfr : RealFourierCoefficients f) (hgr : RealFourierCoefficients g)
    (hnew : ∀ x, planeFourierSeries f g x = curveDefect localT (d.corrected p q f g).curve ξ x) :
    (d.corrected p q f g).Valid s ξ := by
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

theorem corrected_distance {d : RationalCurveData} {s : ℝ} (p q f g : ℤ → ℂ) :
    curveDistance s (d.corrected p q f g) d = max (fourierNorm s p) (fourierNorm s q) := by
  simp only [curveDistance, corrected, add_sub_cancel_left]

theorem corrected_tangent_distance {d : RationalCurveData} {s : ℝ} (p q f g : ℤ → ℂ) :
    tangentDistance s (d.corrected p q f g) d =
      max (fourierNorm s (fourierDerivativeCoeff 1 p)) (fourierNorm s (fourierDerivativeCoeff 1 q)) := by
  simp only [tangentDistance, corrected, add_sub_cancel_left]

theorem curveDistance_triangle {d e f : RationalCurveData} {s ξ : ℝ}
    (hd : d.Valid s ξ) (he : e.Valid s ξ) (hf : f.Valid s ξ) :
    curveDistance s d f ≤ curveDistance s d e + curveDistance s e f :=
  fourier_maxNorm_sub_triangle hd.ha hd.hb he.ha he.hb hf.ha hf.hb

theorem tangentDistance_triangle {d e f : RationalCurveData} {s ξ : ℝ}
    (hd : d.Valid s ξ) (he : e.Valid s ξ) (hf : f.Valid s ξ) :
    tangentDistance s d f ≤ tangentDistance s d e + tangentDistance s e f :=
  fourier_maxNorm_sub_triangle hd.hva hd.hvb he.hva he.hvb hf.hva hf.hvb

end RationalCurveData
end HYM034.Foundation.Construction
