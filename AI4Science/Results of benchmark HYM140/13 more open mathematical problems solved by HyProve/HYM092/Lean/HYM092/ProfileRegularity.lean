module

public import HYM092.Profile
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Recover the joint regularity of the five scalar jet entries from the
actual Fréchet derivatives of the C² profile on the open half-cylinder. -/

public section
noncomputable section
open Set
open scoped ContDiff
namespace HYM092.Cylinder

private theorem profile_open (T : ℝ) : IsOpen (Ioi T ×ˢ (univ : Set ℝ)) :=
  isOpen_Ioi.prod isOpen_univ

private theorem timeWithin {T t θ d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi T ×ˢ univ)) (ht : T < t)
    (hd : HasDerivAt (fun s => f (s,θ)) d t) :
    fderivWithin ℝ f (Ioi T ×ˢ univ) (t,θ) (1,0) = d := by
  have hz : (t,θ) ∈ Ioi T ×ˢ (univ : Set ℝ) := ⟨ht,mem_univ _⟩
  rw [fderivWithin_of_isOpen (profile_open T) hz]
  have ha := ((hf _ hz).differentiableAt ((profile_open T).mem_nhds hz)).hasFDerivAt
  have he : HasDerivAt (fun u : ℝ => (u,θ)) ((1,0) : ℝ × ℝ) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t θ)
  exact (ha.comp_hasDerivAt t he).unique hd

private theorem angleWithin {T t θ d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi T ×ˢ univ)) (ht : T < t)
    (hd : HasDerivAt (fun a => f (t,a)) d θ) :
    fderivWithin ℝ f (Ioi T ×ˢ univ) (t,θ) (0,1) = d := by
  have hz : (t,θ) ∈ Ioi T ×ˢ (univ : Set ℝ) := ⟨ht,mem_univ _⟩
  rw [fderivWithin_of_isOpen (profile_open T) hz]
  have ha := ((hf _ hz).differentiableAt ((profile_open T).mem_nhds hz)).hasFDerivAt
  have he : HasDerivAt (fun v : ℝ => (t,v)) ((0,1) : ℝ × ℝ) θ :=
    HasDerivAt.prodMk (hasDerivAt_const θ t) (hasDerivAt_id θ)
  exact (ha.comp_hasDerivAt θ he).unique hd

namespace LocalProfile
variable (P : LocalProfile)

theorem continuousOn_val :
    ContinuousOn (fun z : ℝ × ℝ => (P.jet z.1 z.2).val) (Ioi P.threshold ×ˢ univ) :=
  P.smooth.continuousOn

theorem fderivWithin_val_time {t θ : ℝ} (ht : P.threshold < t) :
    fderivWithin ℝ (fun z : ℝ × ℝ => (P.jet z.1 z.2).val)
      (Ioi P.threshold ×ˢ univ) (t,θ) (1,0) = (P.jet t θ).dt :=
  timeWithin (P.smooth.differentiableOn (by norm_num)) ht (P.valid t ht θ).1

theorem fderivWithin_val_angle {t θ : ℝ} (ht : P.threshold < t) :
    fderivWithin ℝ (fun z : ℝ × ℝ => (P.jet z.1 z.2).val)
      (Ioi P.threshold ×ˢ univ) (t,θ) (0,1) = (P.jet t θ).da :=
  angleWithin (P.smooth.differentiableOn (by norm_num)) ht (P.valid t ht θ).2.2.1

theorem contDiffOn_dt :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (P.jet z.1 z.2).dt) (Ioi P.threshold ×ˢ univ) := by
  apply ((P.smooth.fderivWithin ((profile_open _).uniqueDiffOn) (by norm_num)).clm_apply
    (contDiffOn_const (c := ((1,0) : ℝ × ℝ)))).congr
  exact fun z hz => (P.fderivWithin_val_time hz.1).symm

theorem contDiffOn_da :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (P.jet z.1 z.2).da) (Ioi P.threshold ×ˢ univ) := by
  apply ((P.smooth.fderivWithin ((profile_open _).uniqueDiffOn) (by norm_num)).clm_apply
    (contDiffOn_const (c := ((0,1) : ℝ × ℝ)))).congr
  exact fun z hz => (P.fderivWithin_val_angle hz.1).symm

theorem continuousOn_dt :
    ContinuousOn (fun z : ℝ × ℝ => (P.jet z.1 z.2).dt) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_dt.continuousOn

theorem continuousOn_da :
    ContinuousOn (fun z : ℝ × ℝ => (P.jet z.1 z.2).da) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_da.continuousOn

theorem fderivWithin_dt_time {t θ : ℝ} (ht : P.threshold < t) :
    fderivWithin ℝ (fun z : ℝ × ℝ => (P.jet z.1 z.2).dt)
      (Ioi P.threshold ×ˢ univ) (t,θ) (1,0) = (P.jet t θ).dtt :=
  timeWithin (P.contDiffOn_dt.differentiableOn (by norm_num)) ht (P.valid t ht θ).2.1

theorem fderivWithin_da_angle {t θ : ℝ} (ht : P.threshold < t) :
    fderivWithin ℝ (fun z : ℝ × ℝ => (P.jet z.1 z.2).da)
      (Ioi P.threshold ×ˢ univ) (t,θ) (0,1) = (P.jet t θ).daa :=
  angleWithin (P.contDiffOn_da.differentiableOn (by norm_num)) ht (P.valid t ht θ).2.2.2

theorem continuousOn_dtt :
    ContinuousOn (fun z : ℝ × ℝ => (P.jet z.1 z.2).dtt) (Ioi P.threshold ×ˢ univ) := by
  apply ((P.contDiffOn_dt.continuousOn_fderivWithin ((profile_open _).uniqueDiffOn)
    (by norm_num)).clm_apply (continuousOn_const (c := ((1,0) : ℝ × ℝ)))).congr
  exact fun z hz => (P.fderivWithin_dt_time hz.1).symm

theorem continuousOn_daa :
    ContinuousOn (fun z : ℝ × ℝ => (P.jet z.1 z.2).daa) (Ioi P.threshold ×ˢ univ) := by
  apply ((P.contDiffOn_da.continuousOn_fderivWithin ((profile_open _).uniqueDiffOn)
    (by norm_num)).clm_apply (continuousOn_const (c := ((0,1) : ℝ × ℝ)))).congr
  exact fun z hz => (P.fderivWithin_da_angle hz.1).symm

private theorem pos_time {z : ℝ × ℝ} (hz : z ∈ Ioi P.threshold ×ˢ (univ : Set ℝ)) : 0 < z.1 :=
  lt_trans (lt_trans zero_lt_one P.one_lt) hz.1

theorem contDiffOn_factor {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun z : ℝ × ℝ => factor z.1) (Ioi P.threshold ×ˢ univ) := by
  exact contDiff_fst.contDiffOn.exp.mul
    ((contDiff_fst.contDiffOn.inv fun z hz => (P.pos_time hz).ne').pow 2)

theorem contDiffOn_physical :
    ContDiffOn ℝ 2 (fun z : ℝ × ℝ => physical P z.1 z.2) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_factor.mul P.smooth

theorem contDiffOn_physicalT :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => physicalT P z.1 z.2) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_factor.mul <| P.contDiffOn_dt.add <|
    (contDiffOn_const.sub (contDiffOn_const.div contDiff_fst.contDiffOn
      fun z hz => (P.pos_time hz).ne')).mul (P.smooth.of_le (by norm_num))

theorem contDiffOn_physicalA :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => physicalA P z.1 z.2) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_factor.mul P.contDiffOn_da

theorem continuousOn_physical :
    ContinuousOn (fun z : ℝ × ℝ => physical P z.1 z.2) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_physical.continuousOn

theorem continuousOn_physicalT :
    ContinuousOn (fun z : ℝ × ℝ => physicalT P z.1 z.2) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_physicalT.continuousOn

theorem continuousOn_physicalA :
    ContinuousOn (fun z : ℝ × ℝ => physicalA P z.1 z.2) (Ioi P.threshold ×ˢ univ) :=
  P.contDiffOn_physicalA.continuousOn

end LocalProfile
end HYM092.Cylinder
