import Formal.CoinIntervals

namespace HYM072
namespace CoinTable
variable {D R : ℕ}

theorem slot_code_label (T : CoinTable D) (a b : Fin 4) (i : Fin (T.count a b)) :
    (T.slotCode a (.inl ⟨b,i⟩)).val=T.start a b+i.val := by
  sorry


theorem interval_test_slot (T : CoinTable (2^R)) (a b : Fin 4) (p : Fin 4×Fin (2^R)) :
    T.intervalTest (a,b) p ↔ ∃ i : Fin (T.count a b), p=(a,T.slotCode a (.inl ⟨b,i⟩)) := by
  sorry


theorem translated_slot_value (T : CoinTable (2^R)) (a b : Fin 4) (i : Fin (T.count a b)) :
    let z := T.slotCode a (.inl ⟨b,i⟩)
    T.mate (a,z)=(b,(T.translatedCoin a b z).toFin) := by
  sorry


theorem active_interval_action (T : CoinTable (2^R)) (k : Fin 4×Fin 4) (p : Fin 4×Fin (2^R))
    (h : T.intervalTest k p) : T.mate p=(k.2,(T.translatedCoin k.1 k.2 p.2).toFin) := by
  sorry


theorem idle_interval_action (T : CoinTable (2^R)) (p : Fin 4×Fin (2^R))
    (h : ∀ k, ¬T.intervalTest k p) : T.mate p=p := by
  sorry

end CoinTable
end HYM072
