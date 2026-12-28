/- Proof of T2 (Stmt_strongMinExists). -/
import TwoLevel.Spec

open Matrix

namespace CDCert.TwoLevel
open CDCert

theorem ind_sdiff {n : ℕ} {y y0 : Finset (Fin n)} (h : y0 ⊆ y) : ind (y \ y0) = ind y - ind y0 := by
  funext c
  by_cases h1 : c ∈ y0
  · have h2 : c ∈ y := h h1
    simp [ind, h1, h2, Finset.mem_sdiff]
  · by_cases h2 : c ∈ y <;> simp [ind, h1, h2, Finset.mem_sdiff]

theorem stmt_strongMinExists : Stmt_strongMinExists := by
  intro E x hx
  classical
  obtain ⟨y, hy, hmin⟩ := (x.powerset.filter (fun y => E.IsLogical (ind y))).exists_min_image Finset.card
    ⟨x, by simp [hx]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hy
  obtain ⟨hyx, hyH, hyL⟩ := hy
  refine ⟨y, hyx, ⟨hyH, hyL⟩, ?_⟩
  intro y0 hsub hne hneq hH
  have hlt : y0.card < y.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hneq⟩)
  by_cases hL : E.L *ᵥ ind y0 = 0
  · have hlog : E.IsLogical (ind (y \ y0)) := by
      rw [ind_sdiff hsub]
      exact ⟨by rw [mulVec_sub, hyH, hH, sub_zero], by rw [mulVec_sub, hL, sub_zero]; exact hyL⟩
    have h1 := hmin (y \ y0) (by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun a ha => hyx (Finset.mem_sdiff.1 ha).1, hlog⟩)
    have h2 : (y \ y0).card < y.card := Finset.card_lt_card (Finset.sdiff_ssubset hsub hne)
    omega
  · have h1 := hmin y0 (by
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hsub.trans hyx, hH, hL⟩)
    omega

end CDCert.TwoLevel
