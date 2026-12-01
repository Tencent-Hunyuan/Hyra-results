module

public import HYM092.ModeConstruction
public import HYM092.Synthesis
public import HYM092.ProfileLocalization
public import HYM092.Resolvent
public import HYM092.SpatialBridge

public section
noncomputable section
namespace HYM092

/-- The stationary maximal distributional domain contains an L² function
outside the energy space, for a single real autonomous solenoidal drift. -/
theorem domain_obstruction :
    ∃ b : Velocity, ∃ v f : Scalar, L2Velocity b ∧ DivergenceFree b ∧
      OperatorGraph b v f ∧ ¬ H1Scalar v := by
  obtain ⟨modes⟩ := Cylinder.modeFamily_nonempty
  exact localize_profile modes.toProfile

/-- One and the same drift supplies a nonparabolic distributional solution
on every finite positive time interval. -/
theorem autonomous : AutonomousStatement := by
  obtain ⟨b,v,f,hb,hdiv,hgraph,hbad⟩ := domain_obstruction
  obtain ⟨z,hz,hzbad⟩ := eigenfunction_of_domain_obstruction hb hgraph hbad
    (fun _ hg => exists_energy_resolvent hb hdiv hg)
  exact autonomous_of_eigenfunction hb hdiv hz hzbad

/-- Both existence questions of HYM092, on the real flat unit two-torus. -/
theorem original : OriginalStatement := original_of_autonomous autonomous

end HYM092
