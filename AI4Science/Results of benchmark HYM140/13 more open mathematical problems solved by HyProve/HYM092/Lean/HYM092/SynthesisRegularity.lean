module

public import HYM092.SynthesisBounds

/-! Termwise derivatives of the cosine expansion and joint C² regularity. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HYM092.Cylinder.ModeFamily

inductive Partial | val | dt | da | dtt | mixed | daa

def atMode (P : ModeFamily) (c : Partial) (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  match c with
  | .val => (P.term k z.1 z.2).val
  | .dt => (P.term k z.1 z.2).dt
  | .da => (P.term k z.1 z.2).da
  | .dtt => (P.term k z.1 z.2).dtt
  | .mixed => P.mixed k z.1 z.2
  | .daa => (P.term k z.1 z.2).daa

def synthesized (P : ModeFamily) (c : Partial) (z : ℝ × ℝ) : ℝ :=
  series (fun k => P.atMode c k z)

def strip (P : ModeFamily) : Set (ℝ × ℝ) := Ioi P.threshold ×ˢ univ

theorem strip_open (P : ModeFamily) : IsOpen P.strip := isOpen_Ioi.prod isOpen_univ

theorem upper_atMode (P : ModeFamily) (c : Partial) (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ P.strip) :
    ‖P.atMode c (k+1) z‖ ≤ P.majorant k/z.1 := by
  obtain ⟨v,tv,tt,a,aa,ta⟩ := P.term_bounds k hz.1 z.2
  cases c
  · exact v
  · exact tv
  · exact a
  · exact tt
  · exact ta
  · exact aa

theorem uniform_atMode (P : ModeFamily) (c : Partial) (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ P.strip) :
    ‖P.atMode c (k+1) z‖ ≤ P.majorant k :=
  (P.upper_atMode c k hz).trans (P.majorant_div_le k hz.1)

theorem continuous_atMode (P : ModeFamily) (c : Partial) (k : ℕ) :
    ContinuousOn (P.atMode c k) P.strip := by
  have hm : MapsTo Prod.fst P.strip (Ioi P.threshold) := fun _ hz => hz.1
  have c₀ := (P.cont₀ k).comp continuous_fst.continuousOn hm
  have c₁ := (P.cont₁ k).comp continuous_fst.continuousOn hm
  have c₂ := (P.cont₂ k).comp continuous_fst.continuousOn hm
  have hcos : ContinuousOn (fun z : ℝ × ℝ => Real.cos (freq k * z.2)) P.strip :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn
  have hsin : ContinuousOn (fun z : ℝ × ℝ => Real.sin (freq k * z.2)) P.strip :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).continuousOn
  cases c
  · exact c₀.mul hcos
  · exact c₁.mul hcos
  · exact (continuousOn_const.mul c₀).mul hsin
  · exact c₂.mul hcos
  · exact (continuousOn_const.mul c₁).mul hsin
  · exact (continuousOn_const.mul c₀).mul hcos

theorem continuous_synthesized (P : ModeFamily) (c : Partial) :
    ContinuousOn (P.synthesized c) P.strip :=
  (P.continuous_atMode c 0).add
    (continuousOn_tsum (fun k => P.continuous_atMode c (k+1)) P.summable
      (fun k _ hz => P.uniform_atMode c k hz))

theorem has_time_synthesized (P : ModeFamily) (c d : Partial)
    (hder : ∀ k t, P.threshold < t → ∀ θ,
      HasDerivAt (fun s => P.atMode c k (s,θ)) (P.atMode d k (t,θ)) t)
    {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun s => P.synthesized c (s,θ)) (P.synthesized d (t,θ)) t := by
  have hs : Summable (fun k : ℕ => P.atMode c (k+1) (t,θ)) :=
    P.summable.of_norm_bounded (fun k => P.uniform_atMode c k ⟨ht, mem_univ θ⟩)
  exact (hder 0 t ht θ).add
    (hasDerivAt_tsum_of_isPreconnected (u := P.majorant) (t := Ioi P.threshold)
      P.summable isOpen_Ioi isPreconnected_Ioi (fun k x hx => hder (k+1) x hx θ)
      (fun k x hx => P.uniform_atMode d k ⟨hx, mem_univ θ⟩) ht hs ht)

theorem has_angle_synthesized (P : ModeFamily) (c d : Partial)
    (hder : ∀ k t, P.threshold < t → ∀ θ,
      HasDerivAt (fun x => P.atMode c k (t,x)) (P.atMode d k (t,θ)) θ)
    {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun x => P.synthesized c (t,x)) (P.synthesized d (t,θ)) θ := by
  have hs : Summable (fun k : ℕ => P.atMode c (k+1) (t,θ)) :=
    P.summable.of_norm_bounded (fun k => P.uniform_atMode c k ⟨ht, mem_univ θ⟩)
  exact (hder 0 t ht θ).add
    (hasDerivAt_tsum (u := P.majorant) P.summable (fun k x => hder (k+1) t ht x)
      (fun k x => P.uniform_atMode d k ⟨ht, mem_univ x⟩) hs θ)

theorem val_dt (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun s => P.synthesized .val (s,θ)) (P.synthesized .dt (t,θ)) t :=
  P.has_time_synthesized .val .dt (fun k t h θ => by
    simpa only [atMode, term, mode] using (P.deriv₀ k t h).mul_const (Real.cos (freq k*θ))) ht θ

theorem dt_dtt (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun s => P.synthesized .dt (s,θ)) (P.synthesized .dtt (t,θ)) t :=
  P.has_time_synthesized .dt .dtt (fun k t h θ => by
    simpa only [atMode, term, mode] using (P.deriv₁ k t h).mul_const (Real.cos (freq k*θ))) ht θ

theorem da_mixed (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun s => P.synthesized .da (s,θ)) (P.synthesized .mixed (t,θ)) t :=
  P.has_time_synthesized .da .mixed
    (fun k t h θ => by
      simpa only [atMode, term, mode, mixed] using
        ((P.deriv₀ k t h).const_mul (-freq k)).mul_const (Real.sin (freq k*θ))) ht θ

private theorem cos_deriv (a n θ : ℝ) :
    HasDerivAt (fun x => a * Real.cos (n*x)) ((-n)*a*Real.sin (n*θ)) θ := by
  convert (((hasDerivAt_id θ).const_mul n).cos.const_mul a) using 1 <;> dsimp
  ring

private theorem sin_deriv (a n θ : ℝ) :
    HasDerivAt (fun x => (-n)*a*Real.sin (n*x)) (-(n^2)*a*Real.cos (n*θ)) θ := by
  convert (((hasDerivAt_id θ).const_mul n).sin.const_mul (-n*a)) using 1 <;> dsimp
  ring

theorem val_da (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun x => P.synthesized .val (t,x)) (P.synthesized .da (t,θ)) θ :=
  P.has_angle_synthesized .val .da (fun k t _ θ => by
    simpa only [atMode, term, mode] using cos_deriv (P.q k t) (freq k) θ) ht θ

theorem dt_mixed (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun x => P.synthesized .dt (t,x)) (P.synthesized .mixed (t,θ)) θ :=
  P.has_angle_synthesized .dt .mixed (fun k t _ θ => by
    simpa only [atMode, term, mode, mixed] using cos_deriv (P.q₁ k t) (freq k) θ) ht θ

theorem da_daa (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun x => P.synthesized .da (t,x)) (P.synthesized .daa (t,θ)) θ :=
  P.has_angle_synthesized .da .daa (fun k t _ θ => by
    simpa only [atMode, term, mode] using sin_deriv (P.q k t) (freq k) θ) ht θ

theorem fourierJet_valid (P : ModeFamily) : ValidOn P.threshold P.fourierJet :=
  fun _ ht θ => ⟨P.val_dt ht θ, P.dt_dtt ht θ, P.val_da ht θ, P.da_daa ht θ⟩


end HYM092.Cylinder.ModeFamily
