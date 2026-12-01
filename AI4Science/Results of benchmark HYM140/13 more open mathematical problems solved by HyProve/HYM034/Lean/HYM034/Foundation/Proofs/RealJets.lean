module

public import HYM034.Foundation.Proofs.Analyticity

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def w (x : Plane) : ℝ := x.2 - x.1
def ell (x : Plane) : ℝ := x.2 / 2 - x.1

def jetQ (x : Plane) : ℝ := ell x + (w x) ^ 2 / 2 - (w x) ^ 3 / 2

def jetU (x : Plane) : ℝ := x.1 + w x - ell x + (ell x) ^ 2 -
  3 * (w x) ^ 2 / 2 + 3 * (w x) ^ 3 / 2 + ell x * (w x) ^ 2 - (ell x) ^ 3

def realJet3 (x : Plane) : Plane := (jetU x, jetQ x)

def remainderQ (x : Plane) : ℝ := (w x) ^ 4 / (2 * (1 + w x))

def remainderU (x : Plane) : ℝ :=
  -3 * (w x) ^ 4 / (2 * (1 + w x)) + (w x) ^ 4 / (4 * (1 + w x) ^ 2) -
    ell x * (w x) ^ 3 / (1 + w x) -
    (w x) ^ 2 * ((Q x) ^ 2 + Q x * ell x + (ell x) ^ 2) / (2 * (1 + w x)) +
    (Q x) ^ 4 / (1 + Q x)

theorem Q_eq_ell_add (x : Plane) (hx : 1 + w x ≠ 0) :
    Q x = ell x + (w x) ^ 2 / (2 * (1 + w x)) := by
  unfold Q ell w at *
  field_simp
  ring

/-- Exact finite expansion, not a computer algebra transcript. -/
theorem Q_eq_jet_add_remainder (x : Plane) (hx : 1 + w x ≠ 0) :
    Q x = jetQ x + remainderQ x := by
  rw [Q_eq_ell_add x hx]
  unfold jetQ remainderQ
  field_simp
  ring

theorem localT_eq_realJet_add_remainder (x : Plane) (hx : 1 + w x ≠ 0)
    (hQ : 1 + Q x ≠ 0) :
    localT x = realJet3 x + (remainderU x, remainderQ x) := by
  rw [localT_formula]
  apply Prod.ext
  · change x.1 - (1 + w x)⁻¹ + (1 + Q x)⁻¹ = jetU x + remainderU x
    have hrel := Q_eq_ell_add x hx
    have hz : 2 * (1 + w x) * (Q x - ell x) - (w x) ^ 2 = 0 := by
      rw [hrel]
      field_simp
      ring
    have he : x.1 - (1 + w x)⁻¹ + (1 + Q x)⁻¹ - (jetU x + remainderU x) =
        -(2 * (1 + w x) * (Q x - ell x) - (w x) ^ 2) *
          (2 * ((ell x) ^ 2 + ell x * Q x - ell x + (Q x) ^ 2 - Q x + 1) *
            (1 + w x) - (w x) ^ 2) / (4 * (1 + w x) ^ 2) := by
      unfold jetU remainderU
      field_simp
      ring
    rw [hz] at he
    simpa only [neg_zero, zero_mul, zero_div, sub_eq_zero] using he
  · exact Q_eq_jet_add_remainder x hx

theorem Q_zero : Q (0 : Plane) = 0 := by norm_num [Q]

theorem isBigO_w : w =O[𝓝 (0 : Plane)] (fun x => ‖x‖) := by
  have hf : (fun x : Plane => x.1) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_fst_prod' (f' := fun x : Plane => x)).norm_right
  have hg : (fun x : Plane => x.2) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_snd_prod' (f' := fun x : Plane => x)).norm_right
  exact hg.sub hf

theorem isBigO_ell : ell =O[𝓝 (0 : Plane)] (fun x => ‖x‖) := by
  have hf : (fun x : Plane => x.1) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_fst_prod' (f' := fun x : Plane => x)).norm_right
  have hg : (fun x : Plane => x.2) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_snd_prod' (f' := fun x : Plane => x)).norm_right
  convert (hg.const_mul_left (1 / 2 : ℝ)).sub hf using 1
  funext x
  simp [ell]
  ring

theorem isBigO_Q : Q =O[𝓝 (0 : Plane)] (fun x => ‖x‖) := by
  simpa [Q_zero] using hasFDerivAt_Q.isBigO_sub.norm_right

private theorem isBigO_div_continuous {f g : Plane → ℝ} {n : ℕ}
    (hf : f =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ n))
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) :
    (fun x => f x / g x) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ n) := by
  simpa only [div_eq_mul_inv, mul_one, Pi.inv_apply] using! hf.mul (hg.inv₀ hg0).isBigO

theorem isBigO_remainderQ :
    remainderQ =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 4) := by
  apply isBigO_div_continuous (isBigO_w.pow 4)
  · unfold w
    fun_prop
  · norm_num [w]

theorem isBigO_remainderU :
    remainderU =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 4) := by
  have h₁ : (fun x => -3 * (w x) ^ 4 / (2 * (1 + w x))) =O[𝓝 (0 : Plane)]
      (fun x => ‖x‖ ^ 4) := by
    apply isBigO_div_continuous ((isBigO_w.pow 4).const_mul_left (-3))
    · unfold w
      fun_prop
    · norm_num [w]
  have h₂ : (fun x => (w x) ^ 4 / (4 * (1 + w x) ^ 2)) =O[𝓝 (0 : Plane)]
      (fun x => ‖x‖ ^ 4) := by
    apply isBigO_div_continuous (isBigO_w.pow 4)
    · unfold w
      fun_prop
    · norm_num [w]
  have hew : (fun x => ell x * (w x) ^ 3) =O[𝓝 (0 : Plane)]
      (fun x => ‖x‖ ^ 4) := by
    convert isBigO_ell.mul (isBigO_w.pow 3) using 1
    funext x
    ring
  have h₃ : (fun x => ell x * (w x) ^ 3 / (1 + w x)) =O[𝓝 (0 : Plane)]
      (fun x => ‖x‖ ^ 4) := by
    apply isBigO_div_continuous hew
    · unfold w
      fun_prop
    · norm_num [w]
  have hqe : (fun x => Q x * ell x) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 2) := by
    simpa [pow_two] using isBigO_Q.mul isBigO_ell
  have hwqe : (fun x => (w x) ^ 2 * ((Q x) ^ 2 + Q x * ell x + (ell x) ^ 2))
      =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 4) := by
    convert (isBigO_w.pow 2).mul (((isBigO_Q.pow 2).add hqe).add (isBigO_ell.pow 2)) using 1
    funext x
    ring
  have h₄ : (fun x => (w x) ^ 2 * ((Q x) ^ 2 + Q x * ell x + (ell x) ^ 2) /
      (2 * (1 + w x))) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 4) := by
    apply isBigO_div_continuous hwqe
    · unfold w
      fun_prop
    · norm_num [w]
  have h₅ : (fun x => (Q x) ^ 4 / (1 + Q x)) =O[𝓝 (0 : Plane)]
      (fun x => ‖x‖ ^ 4) := by
    apply isBigO_div_continuous (isBigO_Q.pow 4)
    · exact continuousAt_const.add hasFDerivAt_Q.continuousAt
    · norm_num [Q_zero]
  exact (((h₁.add h₂).sub h₃).sub h₄).add h₅

/-- The degree-three polynomial is the Taylor jet of the actual rational map:
the error is bounded by a constant times the fourth power of the input norm. -/
theorem localT_realJet3_error :
    (fun x => localT x - realJet3 x) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 4) := by
  have hwc : ContinuousAt (fun x : Plane => 1 + w x) 0 := by
    unfold w
    fun_prop
  have hQc : ContinuousAt (fun x : Plane => 1 + Q x) 0 :=
    continuousAt_const.add hasFDerivAt_Q.continuousAt
  have hw0 : 1 + w (0 : Plane) ≠ 0 := by norm_num [w]
  have hQ0 : 1 + Q (0 : Plane) ≠ 0 := by norm_num [Q_zero]
  refine (isBigO_remainderU.prod_left isBigO_remainderQ).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hwc.eventually_ne hw0, hQc.eventually_ne hQ0] with x hx hQ
  rw [localT_eq_realJet_add_remainder x hx hQ]
  abel

end HYM034.Foundation.Construction
