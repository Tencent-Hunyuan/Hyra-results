module

public import HYM092.DiscFlux
public import HYM092.DiscRectangle
public import HYM092.DiscPullback
public import HYM092.ProfileFields
public import HYM092.ProfileRegularity

/-! Green's identity for the actual cylinder profile operator. This
calculation precedes localization and keeps the two fluxes combined. -/

@[expose] public section
noncomputable section
open HYM092.Cylinder Real Set MeasureTheory Filter
open scoped Topology Interval ContDiff
namespace HYM092.DiscEquation

def mixedStream (t a : ℝ) : ℝ := -8*cos (2*a) / t^2

theorem streamA_dt {t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    HasDerivAt (fun u => streamA u a) (mixedStream t a) t := by
  convert (hasDerivAt_inv ht).const_mul (8*cos (2*a)) using 1
  · funext u
    simp [streamA,div_eq_mul_inv]
  · simp only [mixedStream,div_eq_mul_inv]
    ring

theorem streamT_da (t a : ℝ) :
    HasDerivAt (streamT t) (mixedStream t a) a := by
  have h := (Real.hasDerivAt_sin (2*a)).comp a ((hasDerivAt_id a).const_mul 2)
  convert (h.const_mul (-4)).div_const (t^2) using 1
  · rfl
  · simp only [mixedStream]
    ring

def greenRadial (P : LocalProfile) (f : Plane → ℝ) (c t a : ℝ) : ℝ :=
  physical P t a * radD f (t,a) - fluxDensity P t a * (f (t,a)-c)

def greenAngular (P : LocalProfile) (f : Plane → ℝ) (c t a : ℝ) : ℝ :=
  physical P t a * angD f (t,a) - (physicalA P t a - physical P t a * streamT t a) * (f (t,a)-c)

def radialDer (P : LocalProfile) (f : Plane → ℝ) (c t a : ℝ) : ℝ :=
  (physicalT P t a * radD f (t,a) + physical P t a * radD (radD f) (t,a)) -
  ((physicalTT P t a + (physicalT P t a * streamA t a + physical P t a * mixedStream t a)) *
    (f (t,a)-c) + fluxDensity P t a * radD f (t,a))

def angularDer (P : LocalProfile) (f : Plane → ℝ) (c t a : ℝ) : ℝ :=
  (physicalA P t a * angD f (t,a) + physical P t a * angD (angD f) (t,a)) -
  ((physicalAA P t a - (physicalA P t a * streamT t a + physical P t a * mixedStream t a)) *
    (f (t,a)-c) + (physicalA P t a - physical P t a * streamT t a) * angD f (t,a))

def cylinderTestIntegrand (P : LocalProfile) (f : Plane → ℝ) (t a : ℝ) : ℝ :=
  physical P t a *
    ((radD (radD f) (t,a) + angD (angD f) (t,a)) - streamA t a * radD f (t,a) +
      streamT t a * angD f (t,a))

theorem green_divergence (P : LocalProfile) (f : Plane → ℝ) (c : ℝ) {t : ℝ}
    (ht : P.threshold<t) (a : ℝ) :
    cylinderTestIntegrand P f t a = radialDer P f c t a + angularDer P f c t a := by
  dsimp only [cylinderTestIntegrand, radialDer, angularDer, fluxDensity]
  linear_combination (f (t,a)-c) * physical_equation P ht a

theorem radialDer_correct (P : LocalProfile) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    {t : ℝ} (ht : P.threshold<t) (a : ℝ) :
    HasDerivAt (fun u => greenRadial P f c u a) (radialDer P f c t a) t := by
  have hv := physical_hasDerivAt_t P ht a
  have hvt := physicalT_hasDerivAt_t P ht a
  have hsa := streamA_dt (show t≠0 by linarith [P.one_lt]) a
  have hg := hasRadD hf t a
  have hgt := hasRadD (radD_smooth hf) t a
  have hs := (hv.mul hgt).sub ((hvt.add (hv.mul hsa)).mul (hg.sub_const c))
  exact hs

theorem angularDer_correct (P : LocalProfile) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    {t : ℝ} (ht : P.threshold<t) (a : ℝ) :
    HasDerivAt (greenAngular P f c t) (angularDer P f c t a) a := by
  have hv := physical_hasDerivAt_a P ht a
  have hva := physicalA_hasDerivAt_a P ht a
  have hg := hasAngD hf t a
  have hga := hasAngD (angD_smooth hf) t a
  have hs := (hv.mul hga).sub ((hva.sub (hv.mul (streamT_da t a))).mul (hg.sub_const c))
  exact hs

private theorem phys_turn (P : LocalProfile) {t : ℝ} (ht : P.threshold<t) (a : ℝ) :
    physical P t (a+2*π) = physical P t a := by
  rw [show a+2*π=(a+π)+π by ring]
  simp only [physical,P.anti t ht,neg_neg]

private theorem physA_turn (P : LocalProfile) {t : ℝ} (ht : P.threshold<t) (a : ℝ) :
    physicalA P t (a+2*π) = physicalA P t a := by
  rw [←(physical_hasDerivAt_a P ht (a+2*π)).deriv,
    ←(physical_hasDerivAt_a P ht a).deriv, ←deriv_comp_add_const (physical P t) (2*π)]
  exact congrArg (fun g : ℝ → ℝ => deriv g a) (funext (phys_turn P ht))

private theorem angular_periodic (P : LocalProfile) {f : Plane → ℝ}
    (hper : ∀ t a, f (t,a+2*π) = f (t,a)) (c : ℝ) {t : ℝ} (ht : P.threshold<t) :
    greenAngular P f c t π = greenAngular P f c t (-π) := by
  apply at_cut
  intro a
  have hsa : streamT t (a+2*π) = streamT t a := by
    simp only [streamT, mul_add, show 2*(2*π)=2*π+2*π by ring, ←add_assoc, sin_add_two_pi]
  simp only [greenAngular,hper,angular_turn hper,phys_turn P ht,physA_turn P ht,hsa]

private theorem continuous_fields (P : LocalProfile) {K : Set Plane}
    (hK : K ⊆ Ioi P.threshold ×ˢ (univ : Set ℝ)) :
    ContinuousOn (fun z : Plane => physicalTT P z.1 z.2) K ∧
    ContinuousOn (fun z : Plane => physicalAA P z.1 z.2) K ∧
    ContinuousOn (fun z : Plane => streamA z.1 z.2) K ∧
    ContinuousOn (fun z : Plane => streamT z.1 z.2) K ∧
    ContinuousOn (fun z : Plane => mixedStream z.1 z.2) K := by
  have hn : ∀ z ∈ K, z.1 ≠ 0 := by
    intro z hz
    have hs := (hK hz).1
    change P.threshold < z.1 at hs
    linarith [P.one_lt]
  have hz : ∀ z ∈ K, z.1^2 ≠ 0 := fun z h => pow_ne_zero _ (hn z h)
  have hc0 := P.continuousOn_val.mono hK
  have hc1 := P.continuousOn_dt.mono hK
  have hc2 := P.continuousOn_dtt.mono hK
  have hca := P.continuousOn_daa.mono hK
  have hfac : ContinuousOn (fun z : Plane => factor z.1) K :=
    (P.contDiffOn_factor (n:=1)).continuousOn.mono hK
  constructor
  · unfold physicalTT
    exact hfac.mul ((hc2.add (((continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_const.div continuous_fst.continuousOn hn))).mul hc1))).add
      (((continuousOn_const.sub (continuousOn_const.div continuous_fst.continuousOn hn)).add
        (continuousOn_const.div (continuous_fst.pow _).continuousOn hz)).mul hc0))
  refine ⟨hfac.mul hca, ?_, ?_, ?_⟩
  · unfold streamA
    apply ContinuousOn.div _ continuous_fst.continuousOn hn
    fun_prop
  · unfold streamT
    apply ContinuousOn.div _ (continuous_fst.pow _).continuousOn hz
    fun_prop
  · unfold mixedStream
    apply ContinuousOn.div _ (continuous_fst.pow _).continuousOn hz
    fun_prop

theorem annulus_green (P : LocalProfile) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ t a, f (t,a+2*π) = f (t,a)) (c : ℝ)
    {A B : ℝ} (hA : P.threshold<A) (hB : A ≤ B) :
    (∫ t in A..B, ∫ a in -π..π, cylinderTestIntegrand P f t a) =
      radialBoundary P (fun t a => f (t,a)) (fun t a => radD f (t,a)) c B -
      radialBoundary P (fun t a => f (t,a)) (fun t a => radD f (t,a)) c A := by
  let K := uIcc A B ×ˢ uIcc (-π) π
  have ht : ∀ t ∈ uIcc A B, P.threshold<t := by
    intro t hs
    rw [uIcc_of_le hB] at hs
    exact hA.trans_le hs.1
  have hK : K ⊆ Ioi P.threshold ×ˢ (univ : Set ℝ) := fun _ h => ⟨ht _ h.1,mem_univ _⟩
  obtain ⟨hVtt,hVaa,hSa,hSt,hM⟩ := continuous_fields P hK
  have hV := P.continuousOn_physical.mono hK
  have hVt := P.continuousOn_physicalT.mono hK
  have hVa := P.continuousOn_physicalA.mono hK
  have hR := hVt.add (hV.mul hSa)
  have hU := hVa.sub (hV.mul hSt)
  have h₀ : ContinuousOn (fun z : Plane => f z - c) K :=
    hf.continuous.continuousOn.sub continuousOn_const
  have h₁ : ContinuousOn (radD f) K := (radD_smooth hf).continuous.continuousOn
  have h₂ : ContinuousOn (angD f) K := (angD_smooth hf).continuous.continuousOn
  have h₃ : ContinuousOn (radD (radD f)) K := (radD_smooth (radD_smooth hf)).continuous.continuousOn
  have h₄ : ContinuousOn (angD (angD f)) K := (angD_smooth (angD_smooth hf)).continuous.continuousOn
  calc
    _ = ∫ t in A..B, ∫ a in -π..π, radialDer P f c t a + angularDer P f c t a := by
      apply intervalIntegral.integral_congr
      intro t h
      apply intervalIntegral.integral_congr
      intro a _
      exact green_divergence P f c (ht t h) a
    _ = _ := rectangle_green (F:=greenRadial P f c) (G:=greenAngular P f c)
      ((hV.mul h₁).sub (hR.mul h₀))
      (((hVt.mul h₁).add (hV.mul h₃)).sub
        (((hVtt.add ((hVt.mul hSa).add (hV.mul hM))).mul h₀).add (hR.mul h₁)))
      (((hVa.mul h₂).add (hV.mul h₄)).sub
        (((hVaa.sub ((hVa.mul hSt).add (hV.mul hM))).mul h₀).add (hU.mul h₂)))
      (fun t h a _ => radialDer_correct P hf c (ht t h) a)
      (fun t h a _ => angularDer_correct P hf c (ht t h) a)
      (fun t h => angular_periodic P hper c (ht t h))

end HYM092.DiscEquation
