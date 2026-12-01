import HYM080.Classical
import HYM080.Flattening
import HYM080.Maximum
import HYM080.TwoPointOperator
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Comparison of two shifted solution values. Reflecting one spatial noise
direction preserves the Laplacian trace at both points. Vertical monotonicity
then fixes the sign of the radial supersolution error. -/

noncomputable section
open Filter Set
open scoped Topology NNReal
namespace HYM080

theorem radialComparison_of_classical {n : ℕ} {f : ℝ → ℝ} {u : Field n}
    (hc : ClassicalEvolution f u) (hf : Reaction f)
    (hrange : ∀ t : ℝ, 0 < t → ∀ p z, u t p z ∈ Icc 0 1)
    (hvertical : ∀ t : ℝ, 0 < t → ∀ p, Antitone (u t p)) :
    RadialComparison u := by
  intro τ T H φ hτ _ _ hφ hsuper hstart hzero houter
  obtain ⟨K, hK⟩ := hf.regular.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  let U := spatialValue u
  let W (t : ℝ) : TwoPointSpace n → ℝ := twoPointSlice (U t) (φ t)
  let dirs (t : ℝ) (x : TwoPointSpace n) (i : Option (Fin n)) :=
    coupledDirection (radialUnit x.1.1 x.1.2) (deriv (φ t) (twoPointSeparation x)) i
  have hscont : ContinuousOn (Function.uncurry W)
      (Icc τ T ×ˢ {x : TwoPointSpace n | twoPointSeparation x ≤ H}) := by
    rintro ⟨t,x⟩ hx
    have ht := hτ.trans_le hx.1.1
    let pathU (w : ℝ × TwoPointSpace n) : ℝ × PhysicalSpace n :=
      (w.1,(w.2.1.2, w.2.2+φ w.1 ‖w.2.1.2 - w.2.1.1‖))
    let pathL (w : ℝ × TwoPointSpace n) : ℝ × PhysicalSpace n := (w.1,(w.2.1.1,w.2.2))
    have hpU : Continuous pathU := by
      have cp := hφ.continuous
      unfold pathU
      exact continuous_fst.prodMk ((by fun_prop : Continuous (fun w : ℝ × TwoPointSpace n => w.2.1.2)).prodMk
        ((by fun_prop : Continuous (fun w : ℝ × TwoPointSpace n => w.2.2)).add
          (cp.comp (continuous_fst.prodMk (by fun_prop)))))
    have hpL : Continuous pathL := by unfold pathL; fun_prop
    have hUpper : ContinuousAt (Function.uncurry U) (pathU (t,x)) :=
      (hc.jointDerivative t ht (pathU (t,x)).2).continuousAt
    have hLower : ContinuousAt (Function.uncurry U) (pathL (t,x)) :=
      (hc.jointDerivative t ht (pathL (t,x)).2).continuousAt
    exact ((hUpper.comp (f := pathU) hpU.continuousAt).sub
      (hLower.comp (f := pathL) hpL.continuousAt)).continuousWithinAt
  have hi (x : TwoPointSpace n) (hx : twoPointSeparation x ≤ H) : W τ x ≤ 0 :=
    sub_nonpos.mpr (hstart x.1.1 x.1.2 x.2 hx)
  have hz (t : ℝ) (ht : t ∈ Icc τ T) (x : TwoPointSpace n)
      (hx : twoPointSeparation x = 0) : W t x ≤ 0 := by
    rcases x with ⟨⟨p,q⟩,z⟩
    have heq : q=p := sub_eq_zero.mp (norm_eq_zero.mp hx)
    subst q
    exact sub_nonpos.mpr (hzero t ht p z)
  have ho (t : ℝ) (ht : t ∈ Icc τ T) (x : TwoPointSpace n)
      (hx : twoPointSeparation x = H) : W t x ≤ 0 :=
    sub_nonpos.mpr (houter t ht x.1.1 x.1.2 x.2 hx)
  have hb : ∃ M : ℝ, ∀ t ∈ Icc τ T, ∀ x : TwoPointSpace n, twoPointSeparation x ≤ H → W t x ≤ M := by
    refine ⟨1, ?_⟩
    intro t ht x _
    have hh := hτ.trans_le ht.1
    exact sub_le_self _ (hrange t hh x.1.1 x.2).1 |>.trans (hrange t hh x.1.2 _).2
  have hdirs (t : ℝ) (_ht : t ∈ Ioc τ T) (x : TwoPointSpace n)
      (hx : twoPointSeparation x ∈ Ioo 0 H) (i : Option (Fin n)) : ‖dirs t x i‖ ≤ 3 :=
    coupledDirection_norm_le (radialUnit_properties hx.1).1 _ _
  have hop (t : ℝ) (ht : t ∈ Ioc τ T) (x : TwoPointSpace n)
      (hx : twoPointSeparation x ∈ Ioo 0 H) (hpos : 0 < W t x) :
      DifferentiableAt ℝ (fun s => W s x) t ∧
      (∀ i, ContDiffAt ℝ 2 (fun s : ℝ => W t (x + s • dirs t x i)) 0) ∧
      deriv (fun s => W s x) t ≤ ∑ i, lineSecond (W t) x (dirs t x i) + K * W t x := by
    rcases x with ⟨⟨p,q⟩,z⟩
    let r := ‖q-p‖
    let e := radialUnit p q
    let upper := (q,z + φ t r)
    let lower := (p,z)
    let Z := fderiv ℝ (U t) upper (0,1)
    let P := deriv (φ t) r
    have htpos := hτ.trans ht.1
    have he := radialUnit_properties (p := p) (q := q) hx.1
    have ha : ContDiff ℝ 2 (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have hφtime : DifferentiableAt ℝ (fun s => φ s r) t :=
      (hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) t
    have htD := twoPoint_time_chain (U := U) (p := p) (q := q) (z := z)
      (hc.jointDerivative t htpos upper) (hc.jointDerivative t htpos lower) hφtime.hasDerivAt
    change HasDerivAt (fun s => W s ((p,q),z))
      (rhs f u t upper - rhs f u t lower + deriv (fun s => φ s r) t * Z) t at htD
    refine ⟨htD.differentiableAt, ?_, ?_⟩
    · intro i
      have hline : ContDiff ℝ 2 (fun s : ℝ => ((p,q),z) + s • dirs t ((p,q),z) i) := by fun_prop
      have hslice := twoPointSlice_contDiffAt (hc.spatial t htpos) ha (x := ((p,q),z)) hx.1
      refine (show ContDiffAt ℝ 2 (twoPointSlice (U t) (φ t))
        (((p,q),z) + (0:ℝ) • dirs t ((p,q),z) i) from by simpa using hslice).comp 0 hline.contDiffAt
    · have htrace := coupled_trace (hc.spatial t htpos) ha (z := z) hx.1 he.1 he.2
      change ∑ i, lineSecond (W t) ((p,q),z) (dirs t ((p,q),z) i) =
        coordinateLaplacian (U t) upper - coordinateLaplacian (U t) lower +
        (4 / (1 + P^2)) * iteratedDeriv 2 (φ t) r * Z at htrace
      have hd : iteratedDeriv 2 (φ t) r = deriv (deriv (φ t)) r := by
        rw [show iteratedDeriv 2 (φ t) = deriv (iteratedDeriv 1 (φ t)) from iteratedDeriv_succ,
          iteratedDeriv_one]
      rw [hd] at htrace
      have hZ : Z ≤ 0 := by
        have h := (hvertical t htpos q).deriv_nonpos (x := z+φ t r)
        rw [(hc.vertical_deriv htpos q (z+φ t r)).deriv] at h
        exact h
      have hpen := mul_le_mul_of_nonpos_right (hsuper t ht r hx) hZ
      have hupp := hrange t htpos q (z+φ t r)
      have hlow := hrange t htpos p z
      have hrea := hK.dist_le_mul (x := U t upper) hupp (y := U t lower) hlow
      have hdiff : 0 < U t upper - U t lower := hpos
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos hdiff] at hrea
      have hfbound := (le_abs_self (f (U t upper) - f (U t lower))).trans hrea
      rw [htD.deriv, htrace]
      dsimp only [rhs]
      change coordinateLaplacian (U t) upper + f (U t upper) -
        (coordinateLaplacian (U t) lower + f (U t lower)) +
         deriv (fun s => φ s r) t * Z ≤
        coordinateLaplacian (U t) upper - coordinateLaplacian (U t) lower +
        4/(1+P^2)*deriv (deriv (φ t)) r*Z + ↑K*(U t upper - U t lower)
      linarith
  have hW := twoPoint_maximum (W := W) (v := dirs) (K := (K:ℝ)) (C := 3) (H := H)
    K.2 (by norm_num) hscont hb hi hz ho hdirs hop
  intro t ht p q z hr
  exact sub_nonpos.mp (hW t ht ((p,q),z) hr)

end HYM080
