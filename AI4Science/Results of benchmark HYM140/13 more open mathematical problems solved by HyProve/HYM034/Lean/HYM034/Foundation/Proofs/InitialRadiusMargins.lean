module

public import HYM034.Foundation.Proofs.InitialDomain
public import HYM034.Foundation.Proofs.RadiusSmallness

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem initial_radius_margins {s ξ c g r C N₀ N τ : ℝ} {d : RationalCurveData}
    (hs : 0 ≤ s) (hc : 0 < c) (hg : 0 < g) (hr : 0 < r)
    (hd : d.Valid s ξ)
    (hn : max (fourierNorm s d.a) (fourierNorm s d.b) ≤ C*r)
    (hv : max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N₀*r)
    (hgap : 2*g*r^2 ≤ c-fourierNorm s (tangentSquareRemainder c d.va d.vb))
    (hmean : 2*τ ≤ ‖rationalCurveShearCoeff ξ c d.a d.b d.va d.vb 0‖)
    (_hW : 2*C*r+2*r^10 ≤ 1/4) (hQ : 7*C*r+7*r^10 ≤ 1/4)
    (hN : N₀*r+r^10 ≤ N) (hG : 4*N*r^8 ≤ g)
    (hS : shearPerturbationBound N (g*r^2) (r^10) (r^10) ≤ 1)
    (hT : shearPerturbationBound N (g*r^2) (r^10) (r^10) ≤ τ) :
    d.Margins s ξ c (g*r^2) N (r^10) (r^10) (radiusShear N g r) τ := by
  have hr10 : 0 ≤ r^10 := pow_nonneg hr.le _
  have hsmall : 2*(C*r) ≤ 1/2 := by linarith
  obtain ⟨hw,hq⟩ := initial_denominator_bounds hs hd.ha hd.hb hd.har hd.hbr hn hsmall
  have hw' : fourierNorm s (localWFourier d.a d.b) ≤ 1/2 := by linarith
  have hq' : fourierNorm s (localQFourier d.a d.b) ≤ 1/2 := by linarith
  have hγ : 0 < g*r^2 := mul_pos hg (sq_pos_of_pos hr)
  have hN' : max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N := by linarith
  have hgap' : g*r^2 ≤ c-fourierNorm s (tangentSquareRemainder c d.va d.vb) := by nlinarith
  have hL := initial_shear_norm_bound (ξ:=ξ) hs hc hγ hd.ha hd.hb hd.hva hd.hvb
    hd.har hd.hbr hd.hvar hd.hvbr hw' hq' hN' hgap'
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith [le_max_left (fourierNorm s d.va) (fourierNorm s d.vb)]
  · linarith [le_max_right (fourierNorm s d.va) (fourierNorm s d.vb)]
  · have hh := mul_le_mul_of_nonneg_right hG (sq_nonneg r)
    have he : r^8*r^2 = r^10 := by ring
    nlinarith
  · dsimp only [radiusShear]
    linarith
  · linarith

end HYM034.Foundation.Construction
