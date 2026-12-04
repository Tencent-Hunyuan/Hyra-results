import Formal.Verifier
import Mathlib.Tactic

namespace HYM072

theorem match_involution {S : Type*} [LinearOrder S] (mate : S → S)
    (inv : Function.Involutive mate) : Function.Involutive (matchGate mate) := by
  rintro ⟨b,s⟩
  rcases lt_trichotomy s (mate s) with h | h | h
  · cases b <;> simp [matchGate, h, not_lt_of_ge h.le, inv s]
  · cases b <;> simp [matchGate, ← h]
  · cases b <;> simp [matchGate, h, not_lt_of_ge h.le, inv s]

theorem match_conjugates_x {S : Type*} [LinearOrder S] (mate : S → S)
    (inv : Function.Involutive mate) (s : S) :
    matchGate mate (toggle (matchGate mate (false,s))) =
      if mate s = s then (true,s) else (false,mate s) := by
  rcases lt_trichotomy s (mate s) with h | h | h
  · simp [matchGate, toggle, h, not_lt_of_ge h.le, h.ne', inv s]
  · simp [matchGate, toggle, ← h]
  · simp [matchGate, toggle, h, not_lt_of_ge h.le, h.ne, inv s]

private theorem rest_indicator {S : Type*} [DecidableEq S] (p q : Bool × S) :
    (if p.2=q.2 then (1 : ℚ) else 0) =
    (if p=q then 1 else 0) + (if toggle p=q then 1 else 0) := by
  rcases p with ⟨b,s⟩; rcases q with ⟨c,t⟩
  cases b <;> cases c <;> by_cases h : s=t <;> simp [toggle,h]

theorem acceptance_decomposition {W C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    [DecidableEq W] (F : Bool × (W × C) → Bool × (W × C)) (inv : Function.Involutive F)
    (a b : W) : acceptanceEntry F a b =
      ((if a=b then 1 else 0) + compressedX F a b)/2 := by
  have heq (p q) : (p = F q) ↔ F p = q :=
    ⟨fun h => h ▸ inv q, fun h => (inv p).symm.trans (congrArg F h)⟩
  have count (p : Bool × (W × C)) :
      (∑ d : C, if p = (false,(a,d)) then (1 : ℚ) else 0) =
      if p.1=false ∧ p.2.1=a then 1 else 0 := by
    rcases p with ⟨i,w,z⟩
    cases i <;> by_cases h : w=a <;> simp [h, Prod.mk.injEq]
  have term (c d : C) := rest_indicator (F (false,(b,c))) (F (false,(a,d)))
  simp only [inv.injective.eq_iff, heq (toggle _) (false,_)] at term
  unfold acceptanceEntry compressedX
  simp_rw [term, Finset.sum_add_distrib, count]
  by_cases hab : a=b
  · subst b
    simp only [ite_true, and_self, true_and, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Bool.false_eq_true, and_false, ite_false]
    field_simp [Fintype.card_ne_zero]
  · simp [hab, Ne.symm hab, Prod.mk.injEq]
    ring

namespace CoinTable
variable {D : ℕ} (T : CoinTable D)

theorem partner_involution : Function.Involutive T.partner := by
  rintro ⟨a, (⟨b,i⟩ | z)⟩
  · by_cases h : a=b
    · subst b; simp [partner]
    · simp [partner, h, Ne.symm h]
  · rfl

theorem encoded_involution : Function.Involutive T.mate := by
  intro s
  simp [mate, T.partner_involution (T.code.symm s)]

theorem rev_ne_self {n : ℕ} (hn : Even n) (i : Fin n) : i.rev ≠ i := by
  obtain ⟨s, hs⟩ := hn
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_rev] at this
  omega

theorem active_partner (a b : Fin 4) (i : Fin (T.count a b)) :
    T.partner ⟨a,.inl ⟨b,i⟩⟩ ≠ ⟨a,.inl ⟨b,i⟩⟩ ∧
    (T.partner ⟨a,.inl ⟨b,i⟩⟩).1 = b := by
  by_cases h : a=b
  · subst b
    simpa [partner] using rev_ne_self (T.evenDiag a) i
  · constructor
    · intro h'
      apply Ne.symm h
      simpa [partner,h] using congrArg Sigma.fst h'
    · simp [partner,h]

theorem gate_involutive : Function.Involutive T.gate := by
  letI : LinearOrder (Fin 4 × Fin D) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  exact match_involution _ T.encoded_involution

theorem gate_compression (a b : Fin 4) : compressedX T.gate a b = (T.count a b : ℚ)/D := by
  classical
  letI : LinearOrder (Fin 4 × Fin D) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  let weight (p : Fin 4 × Fin D) : ℚ :=
    if (T.gate (toggle (T.gate (false,p)))).1 = false ∧
      (T.gate (toggle (T.gate (false,p)))).2.1 = a then 1 else 0
  have action (p : Fin 4 × Fin D) : T.gate (toggle (T.gate (false,p))) =
      if T.mate p = p then (true,p) else (false,T.mate p) :=
    by
      have hm := match_conjugates_x _ T.encoded_involution p
      by_cases h : T.mate p = p <;> simpa [gate, h] using hm
  have active (j : Fin 4) (i : Fin (T.count b j)) :
      weight (b, T.slotCode b (.inl ⟨j,i⟩)) = if j=a then 1 else 0 := by
    let s : T.Stub := ⟨b,.inl ⟨j,i⟩⟩
    have hn : T.mate (T.code s) ≠ T.code s := by
      simpa [mate] using (T.active_partner b j i).1
    have hrow : (T.mate (T.code s)).1 = j := by
      simpa [mate, code, s] using (T.active_partner b j i).2
    change weight (T.code s) = _
    simp [weight, action, hn, hrow]
  have idle (z) : weight (b, T.slotCode b (.inr z)) = 0 := by
    let s : T.Stub := ⟨b,.inr z⟩
    change weight (T.code s) = _
    have he : T.mate (T.code s) = T.code s := by simp [mate, s, partner]
    simp [weight, action, he]
  change (∑ c, weight (b,c)) / _ = _
  rw [Fintype.card_fin, ← (T.slotCode b).sum_comp (fun c => weight (b,c)),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [active, idle, T.symm b a]

theorem acceptance_matrix (hp : 0 < D) (a b : Fin 4) :
    acceptanceEntry T.gate a b = ((if a=b then 1 else 0) + (T.count a b : ℚ)/D)/2 := by
  have : Nonempty (Fin D) := ⟨⟨0,hp⟩⟩
  rw [acceptance_decomposition _ T.gate_involutive, T.gate_compression]

end CoinTable
end HYM072
