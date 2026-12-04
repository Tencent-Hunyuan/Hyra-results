import Formal.Anchors
import Mathlib.Tactic
namespace HYM072
variable {S mA mP mN : ℕ}

theorem pin_edges_distinct : Function.Injective (@pinEndpoints S mA mP mN) := by
  intro e f h
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ <;>
    rcases f with ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ | ⟨k,l⟩ <;>
    simp_all [pinEndpoints]

theorem pin_counts :
    Fintype.card (PinZero S mA mP) + Fintype.card (PinOne S mN) = 2*S+(mA+mP+mN) ∧
    Fintype.card (PinEdges S mA mP mN) = S^2+S*(mA+mP+mN) := by
  simp [PinZero, PinOne, PinEdges] <;> constructor <;> ring

theorem wrong_anchor_violations (z : PinZero S mA mP → Bool) (o : PinOne S mN → Bool)
    (h : (∃ i, z i = true) ∨ ∃ j, o j = false) :
    S ≤ (violatedPins z o).card := by
  have count (f : Fin S → PinEdges S mA mP mN) (hf : Function.Injective f)
      (hm : ∀ i, f i ∈ violatedPins z o) : S ≤ (violatedPins z o).card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := violatedPins z o) f (fun i _ => hm i) hf.injOn
  rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
  · rcases i with i | i | i
    · exact count (fun j => .inl (i,j)) (by intro x y h; simpa using h)
        (by intro k; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, Or.inl hi⟩)
    · exact count (fun j => .inr (.inl (i,j))) (by intro x y h; simpa using h)
        (by intro k; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, Or.inl hi⟩)
    · exact count (fun j => .inr (.inr (.inl (i,j)))) (by intro x y h; simpa using h)
        (by intro k; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, Or.inl hi⟩)
  · rcases j with j | j
    · exact count (fun i => .inl (i,j)) (by intro x y h; simpa using h)
        (by intro k; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, Or.inr hj⟩)
    · exact count (fun i => .inr (.inr (.inr (i,j)))) (by intro x y h; simpa using h)
        (by intro k; apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _, Or.inr hj⟩)
end HYM072
