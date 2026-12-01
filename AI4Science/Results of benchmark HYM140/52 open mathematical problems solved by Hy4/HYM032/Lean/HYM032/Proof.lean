module

public import HYM032.Proofs.Distinctness
public import HYM032.Proofs.FinalInvariantRegion

@[expose] public section

noncomputable section

namespace HYM032

theorem angleDirection_isUnit (θ : ℝ) : IsUnitDirection (angleDirection θ) := by
  simp [IsUnitDirection, angleDirection]

theorem SameDirectedXRay.ae {K L : Set Plane} {p : Plane}
    (h : SameDirectedXRay K L p) : SameDirectedXRayAE K L p :=
  Filter.Eventually.of_forall fun θ => h _ (angleDirection_isUnit θ)

/-- A pointwise counterexample also refutes almost-everywhere uniqueness. -/
theorem not_conjecture_of_counterexample (h : Counterexample) : ¬ Conjecture := by
  obtain ⟨K, L, p₁, p₂, hK, hL, hp, hne, hdis, _, h₁, h₂⟩ := h
  intro hc
  exact hne (hc K L p₁ p₂ hK hL hp hdis h₁.ae h₂.ae).symm

/-- The X-ray and distinctness conclusions of the invariant-region construction.
The required region is constructed unconditionally below. -/
theorem counterexample_of_invariant_region {A : Set Plane}
    (hcompact : IsCompact A) (hint : (interior A).Nonempty)
    (hpos : Construction.AboveAxis A)
    (hVpos : Construction.AboveAxis (Construction.V '' A))
    (hinv : Construction.T '' A = A)
    (hK : IsPlanarConvexBody (Construction.psi '' A))
    (hL : IsPlanarConvexBody (Construction.psi '' (Construction.V '' A))) :
    Counterexample := by
  have himages := Construction.images_eq_of_invariant A hinv
  have hHpos : Construction.AboveAxis (Construction.H '' A) := by
    rw [← himages]
    exact hVpos
  refine ⟨Construction.psi '' A, Construction.psi '' (Construction.V '' A),
    Construction.p₁, Construction.p₂, hK, hL, ?_,
    Construction.psi_images_distinct hcompact hint hpos hVpos, ?_, ?_,
    Construction.V_sameXRay hpos hVpos, ?_⟩
  · norm_num [Construction.p₁, Construction.p₂]
  · exact Construction.disjoint_sourceLine_of_positive _ (Construction.psi_above hpos)
  · exact Construction.disjoint_sourceLine_of_positive _ (Construction.psi_above hVpos)
  · rw [himages]
    exact Construction.H_sameXRay hpos hHpos

/-- Geometric reduction used by the unconditional final theorem. -/
theorem counterexample_of_convex_invariant_region {A : Set Plane}
    (hcompact : IsCompact A) (hint : (interior A).Nonempty)
    (hpos : Construction.AboveAxis A)
    (hVpos : Construction.AboveAxis (Construction.V '' A))
    (hinv : Construction.T '' A = A)
    (hK : Convex ℝ (Construction.psi '' A))
    (hL : Convex ℝ (Construction.psi '' (Construction.V '' A))) :
    Counterexample :=
  counterexample_of_invariant_region hcompact hint hpos hVpos hinv
    (Construction.convexBody_psi_image hcompact hint hpos hK)
    (Construction.convexBody_psi_V_image hcompact hint hVpos hL)

/-- The submitted two-source construction gives a genuine counterexample.
There are no extra analytic, arithmetic or geometric hypotheses. -/
theorem counterexample : Counterexample := by
  obtain ⟨A,hcompact,hinterior,hpos,hVpos,hinv,hK,hL⟩ :=
    Construction.exists_final_invariant_region
  exact counterexample_of_convex_invariant_region hcompact hinterior hpos hVpos hinv hK hL

theorem not_conjecture : ¬ Conjecture := not_conjecture_of_counterexample counterexample

end HYM032
