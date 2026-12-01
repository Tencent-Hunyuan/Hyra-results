module

public import HYM034.Foundation.Proofs.XRay

@[expose] public section

noncomputable section
open Set

namespace HYM034.Foundation.Construction

/-- A compact set invariant under the vertical shear must be contained in its
fixed axis. This uses extrema on an actual compact fiber, not sampled points. -/
theorem fst_eq_zero_of_V_invariant {A : Set Plane} (hA : IsCompact A)
    (hVA : V '' A = A) {x : Plane} (hx : x ∈ A) : x.1 = 0 := by
  let F : Set Plane := A ∩ {y | y.1 = x.1}
  have hF : IsCompact F := hA.inter_right (isClosed_eq continuous_fst continuous_const)
  have hne : F.Nonempty := ⟨x, hx, rfl⟩
  obtain ⟨m, hm, hmax⟩ := hF.exists_isMaxOn hne continuous_snd.continuousOn
  have hVmA : V m ∈ A := by
    rw [← hVA]
    exact ⟨m, hm.1, rfl⟩
  have hVmF : V m ∈ F := ⟨hVmA, hm.2⟩
  have hplus := hmax hVmF
  have hmimage : m ∈ V '' A := by rw [hVA]; exact hm.1
  obtain ⟨z, hz, hzm⟩ := hmimage
  have hzf : z.1 = m.1 := by simpa [V] using congrArg Prod.fst hzm
  have hzs : z.2 - z.1 = m.2 := congrArg Prod.snd hzm
  have hzF : z ∈ F := ⟨hz, hzf.trans hm.2⟩
  have hminus := hmax hzF
  change m.2 - m.1 ≤ m.2 at hplus
  change z.2 ≤ m.2 at hminus
  have hmx : m.1 = x.1 := hm.2
  linarith

theorem exists_fst_ne_zero_of_interior_nonempty {A : Set Plane}
    (hA : (interior A).Nonempty) : ∃ x ∈ A, x.1 ≠ 0 := by
  obtain ⟨x, hx⟩ := hA
  by_cases hfst : x.1 = 0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    refine ⟨(r / 2, x.2), hball ?_, ?_⟩
    · change dist (r / 2, x.2) x < r
      rw [Prod.dist_eq]
      apply max_lt
      · simpa [hfst, Real.dist_eq, abs_of_pos hr] using half_lt_self hr
      · simpa using hr
    · change r / 2 ≠ 0
      exact ne_of_gt (half_pos hr)
  · exact ⟨x, interior_subset hx, hfst⟩

theorem V_image_ne {A : Set Plane} (hA : IsCompact A)
    (hint : (interior A).Nonempty) : V '' A ≠ A := by
  intro heq
  obtain ⟨x, hx, hfst⟩ := exists_fst_ne_zero_of_interior_nonempty hint
  exact hfst (fst_eq_zero_of_V_invariant hA heq hx)

theorem psi_images_distinct {A : Set Plane} (hA : IsCompact A)
    (hint : (interior A).Nonempty) (hpos : AboveAxis A) (hVpos : AboveAxis (V '' A)) :
    psi '' A ≠ psi '' (V '' A) := by
  intro heq
  have h := congrArg (fun B : Set Plane => psiInv '' B) heq
  rw [psiInv_image_psi hpos, psiInv_image_psi hVpos] at h
  exact V_image_ne hA hint h.symm

end HYM034.Foundation.Construction
