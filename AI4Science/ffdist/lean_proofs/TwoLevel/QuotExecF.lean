/- Proof of X9b (Stmt_quotCheckFExec): the faster checked part `quotCheckF` (support arrays, one-pass open-addressing
table). Reuses the X9a lemmas (bitsV, fpCol_bitsV, fpSyn_bitsV, domsOf_eq). . -/
import TwoLevel.QuotExec

open Matrix

namespace CDCert.TwoLevel
open CDCert Exec Fast

/-! ## Support arrays give the list fingerprint -/

theorem fpArr_eq (M : Mx) (key : Array ℕ) (c : ℕ) : fpArr (mkQPre M) key c = fpCol M key c := by
  unfold fpArr fpCol mkQPre
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases M.supp[c]? with
  | none => rfl
  | some l => simp

theorem domConstF_eq (M : Mx) (key : Array ℕ) (D : List ℕ) : domConstF (mkQPre M) key D = domConst M key D := by
  cases D with
  | nil => rfl
  | cons b r => simp only [domConstF, domConst, fpArr_eq]

theorem goalF_eq (M : Mx) (key : Array ℕ) (synd : ByteArray) (doms : List (List ℕ)) :
    goalF (mkQPre M) M key synd doms = goalX M key synd doms := by
  unfold goalF goalX; simp only [fpArr_eq]

/-! ## The loops -/

theorem singlesF_spec (P : QPre) (key : Array ℕ) (availB : ByteArray) (goal : ℕ) : ∀ f c,
    singlesF P key availB goal f c = true → ∀ c', c ≤ c' → c' < c + f → availB.get! c' = 1 → fpArr P key c' ≠ goal := by
  intro f
  induction f with
  | zero => intro c _ c' h1 h2; omega
  | succ f ih =>
    intro c h c' h1 h2 hav
    simp only [singlesF] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hn
      by_cases hc : c' = c
      · subst hc; intro heq; apply hn; simp [hav, heq]
      · exact ih (c + 1) h c' (by omega) (by omega) hav

/-- Writing into an empty slot keeps every successful probe chain. -/
theorem hasGo_set (t : Array ℕ) (j x w : ℕ) (hj : t.getD j 0 = 0) : ∀ f i,
    hasGo t w f i = true → hasGo (t.set! j x) w f i = true := by
  intro f
  induction f with
  | zero => intro i h; simp [hasGo] at h
  | succ f ih =>
    intro i h
    by_cases hij : i = j
    · subst hij
      unfold hasGo at h
      rw [hj] at h
      simp at h
    · have hg : (t.set! j x).getD i 0 = t.getD i 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds]
        simp [Ne.symm hij]
      unfold hasGo at h ⊢
      rw [hg]
      by_cases h0 : (t.getD i 0 == 0) = true
      · rw [if_pos h0] at h; exact absurd h (by simp)
      · rw [if_neg h0] at h ⊢
        by_cases h1 : (t.getD i 0 == w) = true
        · rw [if_pos h1]
        · rw [if_neg h1] at h ⊢; exact ih _ h

/-- Insertion keeps nonzero slots, the size, and every successful probe chain. -/
theorem insGo_keep (t : Array ℕ) (w : ℕ) : ∀ f i t', insGo t w f i = some t' →
    t'.size = t.size ∧ (∀ k, t.getD k 0 ≠ 0 → t'.getD k 0 = t.getD k 0) ∧
    (∀ w' f' i', hasGo t w' f' i' = true → hasGo t' w' f' i' = true) := by
  intro f
  induction f with
  | zero => intro i t' h; simp [insGo] at h
  | succ f ih =>
    intro i t' h
    simp only [insGo] at h
    split at h
    · rename_i h0
      obtain rfl := Option.some.inj h
      have h0' : t.getD i 0 = 0 := by simpa using h0
      refine ⟨by simp, fun k hk => ?_, fun w' f' i' hh => hasGo_set t i w w' h0' f' i' hh⟩
      have hki : k ≠ i := fun e => hk (e ▸ h0')
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      simp [Ne.symm hki]
    · split at h
      · obtain rfl := Option.some.inj h
        exact ⟨rfl, fun _ _ => rfl, fun _ _ _ hh => hh⟩
      · exact ih _ t' h

/-- After a successful insertion of w from slot i, the probe from slot i finds w (w ≠ 0, table of size 4096). -/
theorem insGo_has (t : Array ℕ) (w : ℕ) (hw : w ≠ 0) (hs : t.size = 4096) : ∀ f i t', i < 4096 →
    insGo t w f i = some t' → hasGo t' w f i = true := by
  intro f
  induction f with
  | zero => intro i t' _ h; simp [insGo] at h
  | succ f ih =>
    intro i t' hi h
    unfold insGo at h
    by_cases h0 : (t.getD i 0 == 0) = true
    · rw [if_pos h0] at h
      obtain rfl := Option.some.inj h
      have hget : (t.set! i w).getD i 0 = w := by
        rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        simp [show i < t.size by omega]
      unfold hasGo
      rw [hget]
      simp [hw]
    · rw [if_neg h0] at h
      by_cases hx : (t.getD i 0 == w) = true
      · rw [if_pos hx] at h
        obtain rfl := Option.some.inj h
        unfold hasGo
        rw [if_neg h0, if_pos hx]
      · rw [if_neg hx] at h
        have hkeep := (insGo_keep t w f _ t' h).2.1 i (by simpa using h0)
        have hrec := ih _ t' (Nat.mod_lt _ (by norm_num)) h
        unfold hasGo
        rw [hkeep, if_neg h0, if_neg hx]
        exact hrec

theorem pairsF_spec (P : QPre) (key : Array ℕ) (availB : ByteArray) (goal : ℕ) : ∀ f c t,
    t.size = 4096 →
    (∀ c' < c, availB.get! c' = 1 → hasGo t (fpArr P key c' + 1) 4096 (fpArr P key c' % 4096) = true) →
    pairsF P key availB goal f c t = true →
    (∀ c', c ≤ c' → c' < c + f → availB.get! c' = 1 → fpArr P key c' ≠ goal) ∧
    (∀ a b, a < b → b < c + f → c ≤ b → availB.get! a = 1 → availB.get! b = 1 →
      fpArr P key a ^^^ fpArr P key b ≠ goal) := by
  intro f
  induction f with
  | zero => intro c t _ _ _; exact ⟨fun c' h1 h2 => by omega, fun a b _ h2 h3 => by omega⟩
  | succ f ih =>
    intro c t hs hinv h
    simp only [pairsF] at h
    split at h
    · rename_i hav
      have hav' : availB.get! c = 1 := by simpa using hav
      split at h
      · exact absurd h (by simp)
      · rename_i hno
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hno
        obtain ⟨hng, hnh⟩ := hno
        split at h
        · exact absurd h (by simp)
        · rename_i t' hins
          have hk := insGo_keep t _ _ _ t' hins
          have hhas := insGo_has t _ (by omega) hs _ _ t' (Nat.mod_lt _ (by norm_num)) hins
          have hinv' : ∀ c' < c + 1, availB.get! c' = 1 →
              hasGo t' (fpArr P key c' + 1) 4096 (fpArr P key c' % 4096) = true := by
            intro c' hc' hav2
            by_cases hcc : c' = c
            · subst hcc; exact hhas
            · exact hk.2.2 _ _ _ (hinv c' (by omega) hav2)
          obtain ⟨ih1, ih2⟩ := ih (c + 1) t' (by rw [hk.1, hs]) hinv' h
          refine ⟨fun c' h1 h2 hav2 => ?_, fun a b hab hb hcb hava havb => ?_⟩
          · by_cases hcc : c' = c
            · subst hcc; exact hng
            · exact ih1 c' (by omega) (by omega) hav2
          · by_cases hbc : b = c
            · subst hbc
              intro heq
              have hpart : fpArr P key b ^^^ goal = fpArr P key a := by
                rw [← heq, Nat.xor_comm (fpArr P key a), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              apply hnh
              rw [hpart]
              exact hinv a hab hava
            · exact ih2 a b hab (by omega) (by omega) hava havb
    · rename_i hav
      have hav' : ¬ availB.get! c = 1 := by simpa using hav
      obtain ⟨ih1, ih2⟩ := ih (c + 1) t hs (fun c' hc' hav2 => by
        by_cases hcc : c' = c
        · subst hcc; exact absurd hav2 hav'
        · exact hinv c' (by omega) hav2) h
      refine ⟨fun c' h1 h2 hav2 => ?_, fun a b hab hb hcb hava havb => ?_⟩
      · by_cases hcc : c' = c
        · subst hcc; exact absurd hav2 hav'
        · exact ih1 c' (by omega) (by omega) hav2
      · by_cases hbc : b = c
        · subst hbc; exact absurd havb hav'
        · exact ih2 a b hab (by omega) (by omega) hava havb

theorem domConstF_fun (M : Mx) (key : Array ℕ) : domConstF (mkQPre M) key = domConst M key :=
  funext (domConstF_eq M key)

theorem stmt_quotCheckFExec : Stmt_quotCheckFExec := by
  intro E key sel avail availB syndB ds s hwf _hsz hav _hsz' hsy hq
  classical
  rw [domsOf_eq E hwf hav] at hq
  unfold quotCheckF at hq
  rw [domConstF_fun, goalF_eq] at hq
  simp only [Bool.and_eq_true] at hq
  obtain ⟨⟨hkall, hdall⟩, hgoal0, hmatch⟩ := hq
  -- key bound
  have hk : ∀ d, key.getD d 0 < 2 ^ 62 := by
    intro d
    rw [Array.all_eq_true] at hkall
    rw [Array.getD_eq_getD_getElem?]
    by_cases hd : d < key.size
    · rw [Array.getElem?_eq_getElem hd]
      have h := hkall d hd
      simp only [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
      simp only [Option.getD_some]
      omega
    · rw [Array.getElem?_eq_none (by omega)]; simp
  -- domains
  have hdom : ∀ d ∈ ds, ∃ b r, (E.toMat.nbrs avail d).map Fin.val = b :: r ∧
      ∀ x ∈ (E.toMat.nbrs avail d).map Fin.val, fpCol (ofCols E) key x = fpCol (ofCols E) key b := by
    intro d hd
    rw [List.all_eq_true] at hdall
    exact domConst_spec _ _ _ (hdall _ (List.mem_map.2 ⟨d, hd, rfl⟩))
  have hne : ∀ d ∈ ds, E.toMat.nbrs avail d ≠ [] := by
    intro d hd hnil
    obtain ⟨b, r, hbr, -⟩ := hdom d hd
    rw [hnil] at hbr; simp at hbr
  have hconst : KeyConst E.toMat (keyMat E.m key) avail ds := by
    intro d hd x hx y hy
    obtain ⟨b, r, -, hall⟩ := hdom d hd
    have e := (hall x.val (List.mem_map.2 ⟨x, hx, rfl⟩)).trans (hall y.val (List.mem_map.2 ⟨y, hy, rfl⟩)).symm
    exact (fpCol_bitsV E hwf key x).symm.trans ((congrArg bitsV e).trans (fpCol_bitsV E hwf key y))
  -- the goal
  set g := goalX (ofCols E) key syndB (ds.map (fun d => (E.toMat.nbrs avail d).map Fin.val)) with hgdef
  have hgoalEq : bitsV g = goalQ E.toMat (keyMat E.m key) sel avail ds := by
    rw [hgdef, goalX, foldl_xor_bitsV, fpSyn_bitsV E key (E.toMat.H *ᵥ ind sel) syndB hsy, goalQ, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro d hd
    have hn := hne d hd
    simp only [Function.comp]
    revert hn
    generalize E.toMat.nbrs avail d = N
    intro hn
    cases N with
    | nil => exact absurd rfl hn
    | cons x rest => simp only [List.map_cons, List.headD_cons]; exact fpCol_bitsV E hwf key x
  have hglt : g < 2 ^ 62 := by
    rw [hgdef, goalX]
    exact foldl_xor_lt _ (fun D => fpCol_lt _ key hk _) _ _ (fpSynAux_lt key syndB hk _ _ (by norm_num))
  have hgne : g ≠ 0 := by simpa using hgoal0
  have hne0 : bitsV g ≠ 0 := fun h => hgne (bitsV_inj hglt (by norm_num) (h.trans bitsV_zero.symm))
  refine ⟨hne, hconst, ?_⟩
  intro F hF hFc
  have hKF : keyMat E.m key *ᵥ (E.toMat.H *ᵥ ind F) = ∑ c ∈ F, bitsV (fpCol (ofCols E) key c.val) :=
    (mulVec_mulVec_ind _ _ F).trans (Finset.sum_congr rfl (fun c _ => (fpCol_bitsV E hwf key c).symm))
  suffices hsum : ∑ c ∈ F, bitsV (fpCol (ofCols E) key c.val) ≠ bitsV g by
    exact fun h => hsum (hKF.symm.trans (h.trans hgoalEq.symm))
  have havB : ∀ c ∈ avail, availB.get! c.val = 1 := fun c hc => by rw [hav c, if_pos hc]
  -- singles and pairs, as available
  have hsingle : ∀ a ∈ avail, fpCol (ofCols E) key a.val ≠ g → bitsV (fpCol (ofCols E) key a.val) ≠ bitsV g :=
    fun a _ hne h => hne (bitsV_inj (fpCol_lt _ key hk _) hglt h)
  have hcard01 : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 ∨ 3 ≤ F.card := by omega
  rcases s with _ | _ | _ | s
  · -- s = 0
    have : F = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this; simpa using hne0.symm
  · -- s = 1
    have hs := singlesF_spec _ _ _ _ _ _ hmatch
    rcases hcard01 with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.1 h0]; simpa using hne0.symm
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      have ha : a ∈ avail := hF (Finset.mem_singleton_self a)
      rw [Finset.sum_singleton]
      apply hsingle a ha
      have := hs a.val (Nat.zero_le _) (by simp; exact a.2) (havB a ha)
      rwa [fpArr_eq] at this
    · omega
    · omega
  · -- s = 2
    obtain ⟨hp1, hp2⟩ := pairsF_spec _ _ _ _ _ _ _ (by simp) (fun c' hc' => absurd hc' (Nat.not_lt_zero _)) hmatch
    rcases hcard01 with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.1 h0]; simpa using hne0.symm
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      have ha : a ∈ avail := hF (Finset.mem_singleton_self a)
      rw [Finset.sum_singleton]
      apply hsingle a ha
      have := hp1 a.val (Nat.zero_le _) (by simp; exact a.2) (havB a ha)
      rwa [fpArr_eq] at this
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
      have ha : a ∈ avail := hF (by simp)
      have hb : b ∈ avail := hF (by simp)
      rw [Finset.sum_pair hab, ← bitsV_xor]
      intro h
      have hx := bitsV_inj (xor_lt (fpCol_lt _ key hk _) (fpCol_lt _ key hk _)) hglt h
      have hne' : a.val ≠ b.val := fun e => hab (Fin.ext e)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have := hp2 a.val b.val hlt (by simp; exact b.2) (Nat.zero_le _) (havB a ha) (havB b hb)
        rw [fpArr_eq, fpArr_eq] at this
        exact this hx
      · have := hp2 b.val a.val hlt (by simp; exact a.2) (Nat.zero_le _) (havB b hb) (havB a ha)
        rw [fpArr_eq, fpArr_eq, Nat.xor_comm] at this
        exact this hx
    · omega
  · -- s ≥ 3: rejected
    simp at hmatch


end CDCert.TwoLevel
