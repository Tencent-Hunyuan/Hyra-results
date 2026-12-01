module

public import HYM034.ProjectedStep

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HYM034.Foundation HYM034.Foundation.Construction HYM034.Foundation.Construction.RationalCurveData HYM034.Fourier
namespace HYM034.KAM

structure Safe (F : Plane → Plane) (R : ℝ) (d : RationalCurveData) (s ξ c G L τ : ℝ) : Prop where
  domain : max (fourierNorm s d.a) (fourierNorm s d.b) ≤ R/2
  den : fourierNorm s (tangentSquareRemainder c d.va d.vb) < c
  frame : analyticFrameBound s c d.va d.vb ≤ G
  shear : fourierNorm s (shearCoeff F ξ d.a d.b d.va d.vb) ≤ L
  mean : τ ≤ ‖shearCoeff F ξ d.a d.b d.va d.vb 0‖

def Stable (F : Plane → Plane) (R : ℝ) (d : RationalCurveData) (s ξ c G E H L τ : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ s → ∀ e : RationalCurveData, Valid F e t ξ →
    curveDistance t e d ≤ E → tangentDistance t e d ≤ H → Safe F R e t ξ c G L τ

def changeBound (M N γ E H : ℝ) :=
  let G := N * (1+γ⁻¹)
  8*M*G*((γ⁻¹+4*N^2*γ⁻¹^2)*H) + 8*M*E*G^2

/-- Transfer safety from the initial curve to all curves in the specified
Fourier neighborhood, on each smaller positive strip. -/
theorem reference_stable {F : Plane → Plane} {R M s ξ c γ N E H L τ : ℝ}
    {d : RationalCurveData} (hm : MapBounds F R M) (hc : 0 < c) (hγ : 0 < γ)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hd : Valid F d s ξ)
    (hsize : max (fourierNorm s d.a) (fourierNorm s d.b) + E ≤ R/2)
    (hV : max (fourierNorm s d.va) (fourierNorm s d.vb) + H ≤ N)
    (hgap : γ + 4*N*H ≤ c - fourierNorm s (tangentSquareRemainder c d.va d.vb))
    (hL : 4*M*(N*(1+γ⁻¹))^2 ≤ L)
    (hτ : τ+changeBound M N γ E H ≤ ‖shearCoeff F ξ d.a d.b d.va d.vb 0‖) :
    Stable F R d s ξ c (N*(1+γ⁻¹)) E H L τ := by
  intro t ht hts e he du dv
  have d' := hd.mono hts
  have td := max_le_max (fourierNorm_mono hts hd.ha) (fourierNorm_mono hts hd.hb)
  have tv := max_le_max (fourierNorm_mono hts hd.hva) (fourierNorm_mono hts hd.hvb)
  have dsmall : max (fourierNorm t d.a) (fourierNorm t d.b) ≤ R/2 := by linarith
  have eA := fourierNorm_le_reference he.ha d'.ha
  have eB := fourierNorm_le_reference he.hb d'.hb
  have eaE := (le_max_left _ _).trans du
  have ebE := (le_max_right _ _).trans du
  have eV := fourierNorm_le_reference he.hva d'.hva
  have eW := fourierNorm_le_reference he.hvb d'.hvb
  have evH := (le_max_left _ _).trans dv
  have ewH := (le_max_right _ _).trans dv
  change fourierNorm t (fun k => e.a k-d.a k) ≤ E at eaE
  change fourierNorm t (fun k => e.b k-d.b k) ≤ E at ebE
  change fourierNorm t (fun k => e.va k-d.va k) ≤ H at evH
  change fourierNorm t (fun k => e.vb k-d.vb k) ≤ H at ewH
  have edom : max (fourierNorm t e.a) (fourierNorm t e.b) ≤ R/2 := max_le
    (by linarith [le_max_left (fourierNorm t d.a) (fourierNorm t d.b)])
    (by linarith [le_max_right (fourierNorm t d.a) (fourierNorm t d.b)])
  have dvN : fourierNorm t d.va ≤ N := by linarith [le_max_left (fourierNorm t d.va) (fourierNorm t d.vb)]
  have dwN : fourierNorm t d.vb ≤ N := by linarith [le_max_right (fourierNorm t d.va) (fourierNorm t d.vb)]
  have evN : fourierNorm t e.va ≤ N := by linarith [le_max_left (fourierNorm t d.va) (fourierNorm t d.vb)]
  have ewN : fourierNorm t e.vb ≤ N := by linarith [le_max_right (fourierNorm t d.va) (fourierNorm t d.vb)]
  have hg := fourierNorm_mono hts (weightedFourierSummable_tangentSquareRemainder (ht.le.trans hts) hd.hva hd.hvb c)
  have hg' : γ+4*N*H ≤ c-fourierNorm t (tangentSquareRemainder c d.va d.vb) := by linarith
  have hdgap : γ ≤ c-fourierNorm t (tangentSquareRemainder c d.va d.vb) := by nlinarith [mul_nonneg hN hH]
  have hegap := tangent_domain_stability ht.le hN hH d'.hva d'.hvb he.hva he.hvb
    dvN dwN evN ewN evH ewH hg'
  let G := N*(1+γ⁻¹)
  have dframe := analyticFrameBound_uniform hγ dvN dwN hdgap
  have eframe := analyticFrameBound_uniform hγ evN ewN hegap
  have dden := sub_pos.mp (hγ.trans_le hdgap)
  have eden := sub_pos.mp (hγ.trans_le hegap)
  have dn := moving_normal_bound ht.le hc d'.hva d'.hvb d'.hvar d'.hvbr dden dframe
  have en := moving_normal_bound ht.le hc he.hva he.hvb he.hvar he.hvbr eden eframe
  have rangeR : R/2 ≤ R := by linarith [hm.hr]
  have X := curve_bound_of_coeffs d'.ha d'.hb d'.har d'.hbr (dsmall.trans rangeR)
  have Y := curve_bound_of_coeffs he.ha he.hb he.har he.hbr (edom.trans rangeR)
  have diff := curve_bound_difference ht.le he.ha he.hb d'.ha d'.hb he.har he.hbr d'.har d'.hbr du
  obtain ⟨da,db,dar,dbr,_,_,deq⟩ := normalCoeff_properties ht.le hc d'.hva d'.hvb d'.hvar d'.hvbr dden
  obtain ⟨ea,eb,ear,ebr,_,_,eeq⟩ := normalCoeff_properties ht.le hc he.hva he.hvb he.hvar he.hvbr eden
  have hdn := normalCoeff_difference_bound ht.le hc hγ hN hH d'.hva d'.hvb he.hva he.hvb
    d'.hvar d'.hvbr he.hvar he.hvbr dvN dwN evN ewN evH ewH hdgap hegap
  have nd := curve_bound_difference ht.le ea eb da db ear ebr dar dbr hdn
  simp_rw [eeq,deq] at nd
  let Sd := shearValue F ξ d.curve (planeFourierSeries d.va d.vb)
  let Se := shearValue F ξ e.curve (planeFourierSeries e.va e.vb)
  have ds := (shear_bound (ξ := ξ) hm ht.le X dn).canonical ht.le
  have es := (shear_bound (ξ := ξ) hm ht.le Y en).canonical ht.le
  have dd := (shear_change (ξ := ξ) hm ht X Y diff dn en nd).canonical ht.le
  have hcoeff : coeff (fun x => Se x - Sd x) = fun k => coeff Se k-coeff Sd k := by
    apply coeff_eq ht.le (weightedFourierSummable_sub es.1 ds.1) (realFourierCoefficients_sub es.2.1 ds.2.1)
    intro x
    rw [realFourierSeries_sub ht.le es.1 ds.1,es.2.2.1 x,ds.2.2.1 x]
    rfl
  have hchange : fourierNorm t (fun k => coeff Se k-coeff Sd k) ≤ changeBound M N γ E H := by
    rw [← hcoeff]
    exact dd.2.2.2
  have hm' := mean_twist_perturbation ds.1 es.1 (le_refl ‖coeff Sd 0‖) hchange
  refine ⟨edom,eden,eframe,es.2.2.2.trans hL,?_⟩
  change τ ≤ ‖coeff Se 0‖
  change τ+changeBound M N γ E H ≤ ‖coeff Sd 0‖ at hτ
  change ‖coeff Sd 0‖-changeBound M N γ E H ≤ ‖coeff Se 0‖ at hm'
  linarith

end HYM034.KAM
