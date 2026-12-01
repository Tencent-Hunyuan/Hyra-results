module

public import HYM092.Localization
public import HYM092.DiscEquation
public import HYM092.DiscEnergy

/-! The cylinder profile produces one real, autonomous torus drift and a
non-energy element of its maximal distributional domain. -/

public section
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal ContDiff
namespace HYM092
open HYM092.Localization Polar

theorem localize_profile (P : Cylinder.LocalProfile) :
    ∃ b : Velocity, ∃ V F : Scalar, L2Velocity b ∧ DivergenceFree b ∧
      OperatorGraph b V F ∧ ¬ H1Scalar V := by
  let A := P.threshold + 1
  let R := exp (-A)
  have hA : P.threshold < A := by dsimp [A]; linarith
  have h0 : 0 < R := exp_pos _
  have hhalf : R < 1/2 := by
    have h : 2 < exp A := by
      have := add_one_le_exp A
      dsimp [A] at *
      linarith [P.one_lt]
    simpa [R,Real.exp_neg,one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<2) h
  have hR : R ≤ exp (-P.threshold) := (exp_le_exp.mpr (neg_le_neg hA.le))
  have hd : disk R ⊆ disk (exp (-P.threshold)) := fun x hx =>
    (show radius x < R from hx).trans_le hR
  have hm : discVol R ≤ volume.restrict (disk (exp (-P.threshold))) :=
    Measure.restrict_mono hd le_rfl
  have hpunct : disk R \ {0} ⊆ Disc.punctured P := fun _ hx => ⟨hd hx.1, hx.2⟩
  let D : DiskData R := {
    u := Disc.U P
    b := Disc.B
    ψ := Disc.psi
    u2 := (Disc.umemLp P).mono_measure hm
    b12 := (Disc.bmemLp P).1.mono_measure hm
    b22 := (Disc.bmemLp P).2.mono_measure hm
    ψ2 := (Disc.psimemLp P).mono_measure hm
    u_reg := ((Disc.contDiffOn_u P).of_le (by norm_num)).mono hpunct
    b_reg := (Disc.contDiffOn_b P).continuousOn.mono hpunct
    stationary := fun _ hf _ hs => DiscEquation.stationary P hA hf hs
    stream_x := fun _ hf _ hs => DiscEquation.stream_dx P hA hf hs
    stream_y := fun _ hf _ hs => DiscEquation.stream_dy P hA hf hs
    singular := fun _ hr hrR => Disc.inner_no_weakGrad P hr (hrR.trans hR)
  }
  exact localize_disk_data D h0 hhalf

end HYM092
