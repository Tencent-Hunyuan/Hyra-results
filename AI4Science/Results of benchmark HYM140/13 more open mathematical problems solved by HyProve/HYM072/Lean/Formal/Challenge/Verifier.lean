import Formal.Verifier

namespace HYM072

theorem match_involution {S : Type*} [LinearOrder S] (mate : S → S)
    (inv : Function.Involutive mate) : Function.Involutive (matchGate mate) := by
  sorry


theorem match_conjugates_x {S : Type*} [LinearOrder S] (mate : S → S)
    (inv : Function.Involutive mate) (s : S) :
    matchGate mate (toggle (matchGate mate (false,s))) =
      if mate s = s then (true,s) else (false,mate s) := by
  sorry


theorem acceptance_decomposition {W C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [DecidableEq W] (F : Bool × (W × C) → Bool × (W × C)) (inv : Function.Involutive F)
    (a b : W) : acceptanceEntry F a b =
      ((if a=b then 1 else 0) + compressedX F a b)/2 := by
  sorry

namespace CoinTable
variable {D : ℕ} (T : CoinTable D)

theorem partner_involution : Function.Involutive T.partner := by
  sorry


theorem encoded_involution : Function.Involutive T.mate := by
  sorry


theorem rev_ne_self {n : ℕ} (hn : Even n) (i : Fin n) : i.rev ≠ i := by
  sorry


theorem active_partner (a b : Fin 4) (i : Fin (T.count a b)) :
    T.partner ⟨a,.inl ⟨b,i⟩⟩ ≠ ⟨a,.inl ⟨b,i⟩⟩ ∧
    (T.partner ⟨a,.inl ⟨b,i⟩⟩).1 = b := by
  sorry


theorem gate_involutive : Function.Involutive T.gate := by
  sorry


theorem gate_compression (a b : Fin 4) : compressedX T.gate a b = (T.count a b : ℚ)/D := by
  sorry


theorem acceptance_matrix (hp : 0 < D) (a b : Fin 4) :
    acceptanceEntry T.gate a b = ((if a=b then 1 else 0) + (T.count a b : ℚ)/D)/2 := by
  sorry

end CoinTable
end HYM072
