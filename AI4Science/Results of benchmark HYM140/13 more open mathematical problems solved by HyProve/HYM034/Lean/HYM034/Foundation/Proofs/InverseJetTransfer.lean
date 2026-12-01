module

public import HYM034.Foundation.Proofs.HigherConjugacy
public import HYM034.Foundation.Proofs.SymplecticLeading

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A first-order Taylor expansion applied to the difference of two nearby
arguments. The error improves the order of their difference by one. -/
theorem analytic_linear_substitution {A u v : E → E} (L : E →L[ℝ] E) {n : ℕ}
    (ha : AnalyticAt ℝ A 0)
    (hA : (fun z => A z - L z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2))
    (hu : u =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hv : v =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hd : (fun z => u z - v z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ n)) :
    (fun z => A (u z) - A (v z) - L (u z - v z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 1)) := by
  have h := analytic_higher_order_substitution (m := 1)
    (ha.sub (L.analyticAt 0)) hA hu hv hd
  simp only [Pi.sub_apply, Nat.add_comm 1 n] at h
  convert h using 1
  funext z
  rw [map_sub]
  abel

/-- Transfer a leading difference through an actual local inverse. This is
the comparison step needed when earlier normal-form terms are already present. -/
theorem inverse_leading_jet {F N A h : E → E} (L : E →L[ℝ] E) {n : ℕ}
    (ha : AnalyticAt ℝ A 0)
    (hA : (fun z => A z - L z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2))
    (hF : F =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hN : N =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hh : h =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ n))
    (he : (fun z => F z - N z - h z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 1)))
    (hinv : ∀ᶠ z in 𝓝 (0 : E), A (N z) = z) :
    (fun z => A (F z) - z - L (h z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 1)) := by
  have hd : (fun z => F z - N z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ n) := by
    convert (he.trans (norm_pow_isBigO_of_le (Nat.le_succ n))).add hh using 1
    funext z
    abel
  have hl := analytic_linear_substitution L ha hA hF hN hd
  have hr := (L.isBigO_comp (fun z => F z - N z - h z) (𝓝 0)).trans he
  apply (hl.add hr).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hinv] with z hz
  simp only [map_sub, hz]
  abel

/-- The homogeneous difference of two symplectic germs, pulled back by the
linear part of one inverse, is divergence-free. This also covers comparison
with a nonlinear normal form, rather than only with the identity map. -/
theorem symplectic_difference_divergence_zero
    {F N A h : Plane → Plane} (L : Plane →L[ℝ] Plane) {n : ℕ}
    (ha : AnalyticAt ℝ A 0) (haF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hah : ∀ z, AnalyticAt ℝ h z)
    (hA : (fun z => A z - L z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2))
    (hF : F =O[𝓝 (0 : Plane)] (fun z => ‖z‖))
    (hN : N =O[𝓝 (0 : Plane)] (fun z => ‖z‖))
    (hh : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)))
    (he : (fun z => F z - N z - h z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)))
    (hinv : ∀ᶠ z in 𝓝 (0 : Plane), A (N z) = z)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hAω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm A z)
    (hhom : ∀ (t : ℝ) z, h (t • z) = t ^ (n + 2) • h z) :
    ∀ z, planeTrace (fderiv ℝ (fun x => L (h x)) z) = 0 := by
  have hc : AnalyticAt ℝ (A ∘ F) 0 := by
    have ha' : AnalyticAt ℝ A (F 0) := by simpa only [hF0] using ha
    exact ha'.comp haF
  have hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm (A ∘ F) z := by
    filter_upwards [hFω, (hF.trans_tendsto tendsto_norm_zero).eventually hAω]
      with z hf hfA
    exact hfA.comp hf
  apply symplectic_leading_divergence_zero (f := A ∘ F) (h := fun x => L (h x)) hc
    (fun z => (L.analyticAt (h z)).comp (hah z)) hω
    ((L.isBigO_comp h (𝓝 0)).trans hh) _
    (inverse_leading_jet (A := A) (F := F) (N := N) (h := h) L ha hA hF hN hh he hinv)
  intro t z
  rw [hhom, map_smul]

end HYM034.Foundation.Construction
