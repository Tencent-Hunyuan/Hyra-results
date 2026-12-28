/- Proof of X9a (Stmt_quotCheckExec) and X9 (Stmt_quotExec). . -/
import TwoLevel.QuotSound
import CDCert.FastPack

open Matrix

namespace CDCert.TwoLevel
open CDCert Exec Fast

/-! ## Naturals < 2^62 as vectors over ZMod 2 -/

/-- The 62 low bits of a natural as a ZMod 2 vector. -/
def bitsV (x : ℕ) : Fin 62 → ZMod 2 := fun j => if x.testBit j.val then 1 else 0

theorem bitsV_xor (a b : ℕ) : bitsV (a ^^^ b) = bitsV a + bitsV b := by
  funext j
  simp only [bitsV, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit j.val <;> cases b.testBit j.val <;> decide

theorem bitsV_zero : bitsV 0 = 0 := by
  funext j; simp [bitsV]

theorem bitsV_inj {a b : ℕ} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) (h : bitsV a = bitsV b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 62
  · have := congrFun h ⟨i, hi⟩
    simp only [bitsV] at this
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · have h62 : 2 ^ 62 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem xor_lt {a b : ℕ} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) : a ^^^ b < 2 ^ 62 := Nat.xor_lt_two_pow ha hb

theorem foldl_xor_bitsV {α : Type} (g : α → ℕ) : ∀ (l : List α) (a : ℕ),
    bitsV (l.foldl (fun a x => a ^^^ g x) a) = bitsV a + (l.map (fun x => bitsV (g x))).sum := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, bitsV_xor]; abel

theorem foldl_xor_lt {α : Type} (g : α → ℕ) (hg : ∀ x, g x < 2 ^ 62) : ∀ (l : List α) (a : ℕ), a < 2 ^ 62 →
    l.foldl (fun a x => a ^^^ g x) a < 2 ^ 62 := by
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons x l ih => intro a ha; exact ih _ (xor_lt ha (hg x))

/-! ## Column and syndrome fingerprints are the key matrix applied to the semantic vectors -/

theorem list_sum_ite_fin {α : Type} [AddCommMonoid α] {m : ℕ} (g : ℕ → α) : ∀ (l : List ℕ), l.Nodup → (∀ d ∈ l, d < m) →
    (l.map g).sum = ∑ d : Fin m, if d.val ∈ l then g d.val else 0 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hnd hlt
    rcases List.nodup_cons.1 hnd with ⟨ha, hnd'⟩
    have ham : a < m := hlt a (by simp)
    rw [List.map_cons, List.sum_cons, ih hnd' (fun d hd => hlt d (by simp [hd]))]
    have hsplit : ∀ d : Fin m, (if d.val ∈ a :: l then g d.val else 0) =
        (if d = ⟨a, ham⟩ then g a else 0) + (if d.val ∈ l then g d.val else 0) := by
      intro d
      by_cases hd : d = ⟨a, ham⟩
      · subst hd; simp [ha]
      · have hd' : d.val ≠ a := fun h => hd (Fin.ext h)
        simp [hd, hd']
    rw [Finset.sum_congr rfl (fun d _ => hsplit d), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

theorem fpCol_bitsV (E : Cols) (hwf : E.WF) (key : Array ℕ) (c : Fin E.n) :
    bitsV (fpCol (ofCols E) key c.val) = keyMat E.m key *ᵥ colSyn E.toMat c := by
  have hnd := (hwf.2.2.1 c.val c.2).1
  have hlt := (hwf.2.2.1 c.val c.2).2
  unfold fpCol
  rw [foldl_xor_bitsV, bitsV_zero, zero_add]
  show ((E.supp.getD c.val []).map (fun d => bitsV (key.getD d 0))).sum = _
  rw [list_sum_ite_fin (m := E.m) _ _ hnd hlt]
  funext j
  simp only [Finset.sum_apply, mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d.val ∈ E.supp.getD c.val []
  · have h' := h
    rw [Array.getD_eq_getD_getElem?] at h'
    rw [if_pos h]; simp [h', colSyn, Cols.toMat, keyMat, bitsV]
  · have h' := h
    rw [Array.getD_eq_getD_getElem?] at h'
    rw [if_neg h]; simp [h', colSyn, Cols.toMat, keyMat]

theorem fpCol_lt (M : Mx) (key : Array ℕ) (hk : ∀ d, key.getD d 0 < 2 ^ 62) (c : ℕ) : fpCol M key c < 2 ^ 62 :=
  foldl_xor_lt _ hk _ 0 (by norm_num)

theorem fpSynAux_bitsV (key : Array ℕ) (synd : ByteArray) : ∀ (n a : ℕ),
    bitsV (fpSynAux key synd n a) = bitsV a + ∑ d ∈ Finset.range n, if synd.get! d == 1 then bitsV (key.getD d 0) else 0 := by
  intro n
  induction n with
  | zero => intro a; simp [fpSynAux]
  | succ n ih =>
    intro a
    rw [fpSynAux, ih, Finset.sum_range_succ]
    by_cases h : (synd.get! n == 1) = true
    · simp only [h, if_true, bitsV_xor]; abel
    · simp only [h, if_false, add_zero]; simp [Bool.not_eq_true] at h; simp [h]

theorem fpSynAux_lt (key : Array ℕ) (synd : ByteArray) (hk : ∀ d, key.getD d 0 < 2 ^ 62) : ∀ (n a : ℕ), a < 2 ^ 62 →
    fpSynAux key synd n a < 2 ^ 62 := by
  intro n
  induction n with
  | zero => intro a ha; exact ha
  | succ n ih => intro a ha; rw [fpSynAux]; apply ih; split <;> [exact xor_lt ha (hk n); exact ha]

theorem fpSyn_bitsV (E : Cols) (key : Array ℕ) (w : Fin E.m → ZMod 2) (syndB : ByteArray)
    (hsy : ∀ d : Fin E.m, syndB.get! d.val = if w d ≠ 0 then 1 else 0) :
    bitsV (fpSyn (ofCols E) key syndB) = keyMat E.m key *ᵥ w := by
  unfold fpSyn
  rw [fpSynAux_bitsV, bitsV_zero, zero_add]
  show ∑ d ∈ Finset.range E.m, _ = _
  rw [← Fin.sum_univ_eq_sum_range (fun d => if syndB.get! d == 1 then bitsV (key.getD d 0) else 0)]
  funext j
  simp only [mulVec, dotProduct, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro d _
  rw [hsy d]
  generalize w d = v
  have hv : v = 0 ∨ v = 1 := by revert v; decide
  rcases hv with rfl | rfl <;> simp [keyMat, bitsV]

/-! ## Domains, fingerprint array, table, loops -/

theorem nbrsB (E : Cols) (hwf : E.WF) {avail : Finset (Fin E.n)} {availB : ByteArray}
    (hav : ∀ c : Fin E.n, availB.get! c.val = if c ∈ avail then 1 else 0) (d : ℕ) :
    ((ofCols E).touch.getD d []).filter (fun c => availB.get! c == 1) = (E.toMat.nbrs avail d).map Fin.val := by
  unfold Mat.nbrs
  by_cases hd : d < E.m
  · have hd' : d < E.toMat.m := hd
    rw [dif_pos hd', stmt_touch E hwf d hd, List.filter_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro c _
    simp only [Function.comp, hav c]
    show _ = decide (c ∈ avail ∧ (if d ∈ E.supp.getD c.val [] then (1 : ZMod 2) else 0) = 1)
    by_cases h1 : c ∈ avail <;> by_cases h2 : d ∈ E.supp.getD c.val [] <;> simp [h1, h2]
  · have hd' : ¬ d < E.toMat.m := hd
    rw [dif_neg hd']
    have : (ofCols E).touch.getD d [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [touch_size E hwf]; omega)]; rfl
    rw [this]; rfl

theorem domsOf_eq (E : Cols) (hwf : E.WF) {avail : Finset (Fin E.n)} {availB : ByteArray}
    (hav : ∀ c : Fin E.n, availB.get! c.val = if c ∈ avail then 1 else 0) (ds : List ℕ) :
    domsOf (ofCols E) availB ds = ds.map (fun d => (E.toMat.nbrs avail d).map Fin.val) := by
  unfold domsOf
  exact List.map_congr_left (fun d _ => nbrsB E hwf hav d)

theorem fpAllAux_get (M : Mx) (key : Array ℕ) : ∀ (f : ℕ) (a : Array ℕ), a.size + f = M.n → ∀ c, c < M.n →
    (fpAllAux M key f a).getD c 0 = if c < a.size then a.getD c 0 else fpCol M key c := by
  intro f
  induction f with
  | zero => intro a ha c hc; simp [fpAllAux]; omega
  | succ f ih =>
    intro a ha c hc
    rw [fpAllAux, ih _ (by simp; omega) c hc]
    have hx : M.n - (f + 1) = a.size := by omega
    rw [hx]
    simp only [Array.size_push]
    by_cases h1 : c < a.size
    · rw [if_pos (by omega), if_pos h1]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, show c ≠ a.size by omega]
    · rw [if_neg h1]
      by_cases h2 : c = a.size
      · subst h2; simp [Array.getD_eq_getD_getElem?, Array.getElem?_push]
      · rw [if_neg (by omega)]

theorem fpAll_get (M : Mx) (key : Array ℕ) (c : ℕ) (hc : c < M.n) : (fpAll M key).getD c 0 = fpCol M key c := by
  unfold fpAll
  rw [fpAllAux_get M key M.n _ (by simp) c hc]
  simp

theorem tabIns_size (t : Array (List ℕ)) (v : ℕ) : (tabIns t v).size = t.size := Array.size_modify ..

theorem tabHas_ins {t : Array (List ℕ)} (ht : t.size = 4096) (v w : ℕ) (h : tabHas t w = true ∨ w = v) :
    tabHas (tabIns t v) w = true := by
  unfold tabHas tabIns
  have hb : bucket w < 4096 := Nat.mod_lt _ (by norm_num)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  rcases h with h | rfl
  · unfold tabHas at h
    rw [Array.getD_eq_getD_getElem?] at h
    split
    · rename_i hbv
      rw [Array.getElem?_eq_getElem (by omega)] at h ⊢
      simp only [Option.map_some, Option.getD_some] at h ⊢
      simp only [List.contains_cons, h, Bool.or_true]
    · exact h
  · rw [if_pos rfl, Array.getElem?_eq_getElem (by omega)]
    simp

theorem fpTabAux_spec (fps : Array ℕ) (availB : ByteArray) : ∀ (n : ℕ) (t : Array (List ℕ)), t.size = 4096 →
    (∀ w, tabHas t w = true → tabHas (fpTabAux fps availB n t) w = true) ∧
    ∀ c < n, availB.get! c = 1 → tabHas (fpTabAux fps availB n t) (fps.getD c 0) = true := by
  intro n
  induction n with
  | zero => intro t _; exact ⟨fun w h => h, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro t ht
    simp only [fpTabAux]
    have ht' : (if availB.get! n == 1 then tabIns t (fps.getD n 0) else t).size = 4096 := by
      split <;> simp [tabIns_size, ht]
    obtain ⟨ih1, ih2⟩ := ih _ ht'
    refine ⟨fun w hw => ih1 w ?_, fun c hc hav => ?_⟩
    · split
      · exact tabHas_ins ht _ _ (Or.inl hw)
      · exact hw
    · by_cases hcn : c < n
      · exact ih2 c hcn hav
      · have : c = n := by omega
        subst this
        apply ih1
        rw [if_pos (by simp [hav])]
        exact tabHas_ins ht _ _ (Or.inr rfl)

theorem singlesOK_spec (fps : Array ℕ) (availB : ByteArray) (goal : ℕ) : ∀ n, singlesOK fps availB goal n = true →
    ∀ c < n, availB.get! c = 1 → fps.getD c 0 ≠ goal := by
  intro n
  induction n with
  | zero => intro _ c hc; omega
  | succ n ih =>
    intro h c hc hav
    simp only [singlesOK] at h
    split at h
    · rename_i hn
      by_cases hcn : c < n
      · exact ih h c hcn hav
      · have : c = n := by omega
        subst this
        simp [hav] at hn
        rw [Array.getD_eq_getD_getElem?]; exact hn
    · exact absurd h (by simp)

theorem pairsOK_spec (fps : Array ℕ) (availB : ByteArray) (goal : ℕ) (t : Array (List ℕ)) : ∀ n,
    pairsOK fps availB goal t n = true →
    ∀ c < n, availB.get! c = 1 → fps.getD c 0 ≠ goal ∧ tabHas t (fps.getD c 0 ^^^ goal) = false := by
  intro n
  induction n with
  | zero => intro _ c hc; omega
  | succ n ih =>
    intro h c hc hav
    simp only [pairsOK] at h
    split at h
    · rename_i hn
      by_cases hcn : c < n
      · exact ih h c hcn hav
      · have : c = n := by omega
        subst this
        simp [hav] at hn
        rw [Array.getD_eq_getD_getElem?]; exact ⟨hn.1, by simpa using hn.2⟩
    · exact absurd h (by simp)

theorem domConst_spec (M : Mx) (key : Array ℕ) (D : List ℕ) (h : domConst M key D = true) :
    ∃ b r, D = b :: r ∧ ∀ x ∈ D, fpCol M key x = fpCol M key b := by
  cases D with
  | nil => simp [domConst] at h
  | cons b r =>
    refine ⟨b, r, rfl, fun x hx => ?_⟩
    simp only [domConst, List.all_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact h x hx

theorem xor_eq_imp (a b g : ℕ) (h : a ^^^ b = g) : b = a ^^^ g := by
  rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem mulVec_mulVec_ind {k m n : ℕ} (K : Matrix (Fin k) (Fin m) (ZMod 2)) (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (F : Finset (Fin n)) : K *ᵥ (H *ᵥ ind F) = ∑ c ∈ F, K *ᵥ (fun d => H d c) := by
  rw [mulVec_ind, mulVec_sum]

/-! ## X9a -/

theorem stmt_quotCheckExec : Stmt_quotCheckExec := by
  intro E key sel avail availB syndB ds s hwf _hsz hav _hsz' hsy hq
  classical
  rw [domsOf_eq E hwf hav] at hq
  unfold quotCheck at hq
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
    have hs := singlesOK_spec _ _ _ _ hmatch
    rcases hcard01 with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.1 h0]; simpa using hne0.symm
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      have ha : a ∈ avail := hF (Finset.mem_singleton_self a)
      rw [Finset.sum_singleton]
      apply hsingle a ha
      have := hs a.val a.2 (havB a ha)
      rwa [fpAll_get _ _ _ a.2] at this
    · omega
    · omega
  · -- s = 2
    have hp := pairsOK_spec _ _ _ _ _ hmatch
    have htab := (fpTabAux_spec (fpAll (ofCols E) key) availB (ofCols E).n (Array.replicate 4096 []) (by simp)).2
    rcases hcard01 with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.1 h0]; simpa using hne0.symm
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      have ha : a ∈ avail := hF (Finset.mem_singleton_self a)
      rw [Finset.sum_singleton]
      apply hsingle a ha
      have := (hp a.val a.2 (havB a ha)).1
      rwa [fpAll_get _ _ _ a.2] at this
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
      have ha : a ∈ avail := hF (by simp)
      have hb : b ∈ avail := hF (by simp)
      rw [Finset.sum_pair hab, ← bitsV_xor]
      intro h
      have hx := bitsV_inj (xor_lt (fpCol_lt _ key hk _) (fpCol_lt _ key hk _)) hglt h
      have hb' := xor_eq_imp _ _ _ hx
      have h1 := htab b.val b.2 (havB b hb)
      have h2 := (hp a.val a.2 (havB a ha)).2
      rw [fpAll_get _ _ _ b.2, hb'] at h1
      rw [fpAll_get _ _ _ a.2] at h2
      rw [h1] at h2
      exact absurd h2 (by simp)
    · omega
  · -- s ≥ 3: rejected
    simp at hmatch

/-! ## X9 -/

theorem stmt_quotExec : Stmt_quotExec := by
  intro E sel avail st ds s hwf hdisj hrep hnd hodd hpair hq
  obtain ⟨hasz, hssz, -, hav, hsy, -⟩ := hrep
  unfold quotX at hq
  rw [Bool.or_eq_true] at hq
  rcases hq with h | h <;>
    exact stmt_quotSound E.toMat 62 _ sel avail ds s hdisj hnd hodd hpair
      (stmt_quotCheckExec E _ sel avail st.avail st.synd ds s hwf hasz hav hssz hsy h)

end CDCert.TwoLevel
