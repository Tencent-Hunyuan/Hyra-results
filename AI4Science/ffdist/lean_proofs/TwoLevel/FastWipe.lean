/- Stmt_fastTask support : the bitmask S0 replay `wipeB` implies the frozen list replay `wipeX`. -/
import TwoLevel.FastPackF
import TwoLevel.ExecS0

namespace CDCert.TwoLevel.ExecF
open CDCert CDCert.Fast CDCert.TwoLevel.Exec

/-! ### Masks as sublists -/

/-- The entries of t selected by the bits of x (bit k ↔ position k). -/
def selB : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, x => if x.testBit 0 then c :: selB cs (x / 2) else selB cs (x / 2)

lemma div2_and (x y : Nat) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two, Nat.testBit_and]

lemma div2_xor (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two, Nat.testBit_xor]

lemma pmask_cons_bit (p : Nat → Bool) (c : Nat) (cs : List Nat) : (pmask p (c :: cs)).testBit 0 = p c := by
  simp only [pmask, Nat.testBit_zero]; cases p c <;> simp <;> omega

lemma pmask_cons_div (p : Nat → Bool) (c : Nat) (cs : List Nat) : pmask p (c :: cs) / 2 = pmask p cs := by
  simp only [pmask]; cases p c <;> simp <;> omega

lemma selB_zero : ∀ t : List Nat, selB t 0 = [] := by
  intro t; induction t with
  | nil => rfl
  | cons c cs ih => simp [selB, ih]

lemma selB_pmask (p : Nat → Bool) : ∀ t : List Nat, selB t (pmask p t) = t.filter p := by
  intro t; induction t with
  | nil => rfl
  | cons c cs ih =>
    rw [selB, pmask_cons_bit, pmask_cons_div, ih, List.filter_cons]

lemma selB_and (p : Nat → Bool) : ∀ (t : List Nat) (x : Nat), selB t (x &&& pmask p t) = (selB t x).filter p := by
  intro t; induction t with
  | nil => intro x; rfl
  | cons c cs ih =>
    intro x
    rw [selB, selB, Nat.testBit_and, pmask_cons_bit, div2_and, pmask_cons_div, ih]
    by_cases hx : x.testBit 0 <;> by_cases hp : p c <;> simp [hx, hp, List.filter_cons]

lemma selB_andnot (p : Nat → Bool) : ∀ (t : List Nat) (x : Nat),
    selB t (x ^^^ (x &&& pmask p t)) = (selB t x).filter (fun c => !p c) := by
  intro t; induction t with
  | nil => intro x; rfl
  | cons c cs ih =>
    intro x
    rw [selB, selB, Nat.testBit_xor, Nat.testBit_and, pmask_cons_bit, div2_xor, div2_and, pmask_cons_div, ih]
    by_cases hx : x.testBit 0 <;> by_cases hp : p c <;> simp [hx, hp, List.filter_cons]

lemma pmask_lt (p : Nat → Bool) : ∀ t : List Nat, pmask p t < 2 ^ t.length := by
  intro t; induction t with
  | nil => simp [pmask]
  | cons c cs ih => simp only [pmask, List.length_cons, Nat.pow_succ]; split <;> omega

lemma selB_ne_nil : ∀ (t : List Nat) (x : Nat), x ≠ 0 → x < 2 ^ t.length → selB t x ≠ [] := by
  intro t; induction t with
  | nil => intro x hx hlt; simp at hlt; exact absurd hlt hx
  | cons c cs ih =>
    intro x hx hlt
    rw [selB]
    by_cases hb : x.testBit 0
    · rw [if_pos hb]; exact List.cons_ne_nil _ _
    · rw [if_neg hb]
      have hb' : x % 2 = 0 := by rw [Nat.testBit_zero] at hb; simp at hb; omega
      simp only [List.length_cons, Nat.pow_succ] at hlt
      exact ih (x / 2) (by omega) (by omega)

lemma availMask_eq (a : ByteArray) : ∀ (t : List Nat) (bit acc : Nat),
    availMask a t bit acc = acc + bit * pmask (fun c => a.get! c == 1) t := by
  intro t; induction t with
  | nil => intro bit acc; simp [availMask, pmask]
  | cons c cs ih =>
    intro bit acc
    simp only [availMask, pmask, ih]
    by_cases h : (a.get! c == 1) = true
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring

lemma covT_get (M : Mx) (e d : Nat) (he : e < M.m) (hd : d < M.m) :
    (mkPre M).covT.getD (e * M.m + d) 0 = pmask (fun c => cov M (incOf M) c d) (M.touch.getD e []) := by
  show (Array.ofFn _).getD _ _ = _
  rw [ofFn_getD _ _ _ (idx_lt e d M.m he hd)]
  simp only [idx_div e d M.m hd, idx_mod e d M.m hd]

/-! ### The domain relation -/

/-- List domain j = the entries of touch[ds_j] selected by mask j; masks have no bits above the touch length. -/
def RelD (M : Mx) (dsA : Array Nat) (DL : List (List Nat)) (D : Array Nat) : Prop :=
  DL.length = D.size ∧ D.size = dsA.size ∧ ∀ j, j < D.size →
    DL.getD j [] = selB (M.touch.getD (dsA.getD j 0) []) (D.getD j 0) ∧
    D.getD j 0 < 2 ^ (M.touch.getD (dsA.getD j 0) []).length

section
variable (M : Mx) (dsA : Array Nat) (hm : ∀ j < dsA.size, dsA.getD j 0 < M.m)

lemma getD_arr (D : Array Nat) (j : Nat) (h : j < D.size) : D.getD j 0 = D[j] := by
  simp [Array.getD_eq_getD_getElem?, h]

lemma drop_getD {α : Type} (L : List α) (d : α) (j : Nat) (h : j < L.length) : L.drop j = L.getD j d :: L.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]

include hm in
lemma scanB_sound (d i : Nat) (hd : d < M.m) (DL : List (List Nat)) (D : Array Nat) (hR : RelD M dsA DL D) :
    ∀ k j par par', D.size - j = k → j ≤ D.size → scanB (mkPre M) dsA D d i j par = some par' →
      ∃ q, scanFix M (incOf M) d i j (DL.drop j) = some q ∧ par' = (par != q) := by
  obtain ⟨hlen, hsz, hrel⟩ := hR
  intro k
  induction k with
  | zero =>
    intro j par par' hk hj h
    have hj' : j = D.size := by omega
    subst hj'
    rw [scanB, dif_neg (lt_irrefl _)] at h
    obtain rfl := (Option.some.inj h).symm
    refine ⟨false, ?_, by simp⟩
    rw [← hlen, List.drop_length]; rfl
  | succ k ih =>
    intro j par par' hk hj h
    have hjl : j < D.size := by omega
    rw [scanB, dif_pos hjl] at h
    rw [drop_getD DL [] j (by omega), scanFix]
    by_cases hji : (j == i) = true
    · rw [if_pos hji] at h
      obtain ⟨q, hq, hp⟩ := ih (j + 1) par par' (by omega) (by omega) h
      rw [hq]; exact ⟨q, by simp [hji], hp⟩
    · rw [if_neg hji] at h
      have hji' : (j == i) = false := by simpa using hji
      obtain ⟨hDj, hbnd⟩ := hrel j hjl
      have he : dsA.getD j 0 < M.m := hm j (by omega)
      have hcov := covT_get M (dsA.getD j 0) d he hd
      rw [← getD_arr D j hjl] at h
      simp only [mkPre_m, hcov] at h
      set t := M.touch.getD (dsA.getD j 0) []
      set Dj := D.getD j 0
      have hsel : selB t (Dj &&& pmask (fun c => cov M (incOf M) c d) t) = (DL.getD j []).filter (fun c => cov M (incOf M) c d) := by
        rw [selB_and, hDj]
      rw [Nat.land_comm] at h
      by_cases hx0 : (Dj &&& pmask (fun c => cov M (incOf M) c d) t == 0) = true
      · rw [if_pos hx0] at h
        obtain ⟨q, hq, hp⟩ := ih (j + 1) par par' (by omega) (by omega) h
        have hnil : (DL.getD j []).filter (fun c => cov M (incOf M) c d) = [] := by
          rw [← hsel, beq_iff_eq.mp hx0, selB_zero]
        have hall : (DL.getD j []).all (fun c => !cov M (incOf M) c d) = true := by
          rw [List.all_eq_true]; intro c hc
          have := List.filter_eq_nil_iff.mp hnil c hc; simpa using this
        have hfix : fixedAt M (incOf M) d (DL.getD j []) = true := by
          unfold fixedAt; rw [hall, Bool.or_true]
        have hac : allCov M (incOf M) d (DL.getD j []) = false := by
          unfold allCov
          cases hL : DL.getD j [] with
          | nil => simp
          | cons c cs =>
            have := List.filter_eq_nil_iff.mp hnil c (by rw [hL]; exact List.mem_cons_self ..)
            simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_false]
            exact ⟨c, List.mem_cons_self .., by simpa using this⟩
        refine ⟨q, ?_, hp⟩
        rw [hq]; simp only [hji', Bool.false_eq_true, ↓reduceIte, hfix, hac, Bool.bne_false]
      · rw [if_neg hx0] at h
        by_cases hxe : (Dj &&& pmask (fun c => cov M (incOf M) c d) t == Dj) = true
        · rw [if_pos hxe] at h
          obtain ⟨q, hq, hp⟩ := ih (j + 1) (!par) par' (by omega) (by omega) h
          have hxeq := beq_iff_eq.mp hxe
          have hDj0 : Dj ≠ 0 := by
            intro h0; apply hx0; rw [hxeq, h0]; rfl
          have hfeq : (DL.getD j []).filter (fun c => cov M (incOf M) c d) = DL.getD j [] := by
            rw [← hsel, hxeq, hDj]
          have hallc : (DL.getD j []).all (fun c => cov M (incOf M) c d) = true := by
            rw [List.all_eq_true]; intro c hc
            have : c ∈ (DL.getD j []).filter (fun c => cov M (incOf M) c d) := by rw [hfeq]; exact hc
            exact (List.mem_filter.mp this).2
          have hne : DL.getD j [] ≠ [] := by rw [hDj]; exact selB_ne_nil t Dj hDj0 hbnd
          have hfix : fixedAt M (incOf M) d (DL.getD j []) = true := by
            unfold fixedAt; rw [hallc, Bool.true_or]
          have hac : allCov M (incOf M) d (DL.getD j []) = true := by
            unfold allCov; rw [hallc]
            cases hL : DL.getD j [] with
            | nil => exact absurd hL hne
            | cons _ _ => rfl
          refine ⟨q != true, ?_, ?_⟩
          · rw [hq]; simp only [hji', Bool.false_eq_true, ↓reduceIte, hfix, hac]
          · rw [hp]; cases par <;> cases q <;> rfl
        · rw [if_neg hxe] at h; exact absurd h (by simp)

include hm in
lemma stepB_sound (synd : ByteArray) (s : Nat × Nat) (hd : s.1 < M.m) (DL : List (List Nat)) (D D' : Array Nat)
    (hR : RelD M dsA DL D) (h : stepB (mkPre M) synd dsA D s = some D') :
    ∃ DL', stepX M (incOf M) synd DL s = some DL' ∧ RelD M dsA DL' D' := by
  obtain ⟨d, i⟩ := s
  simp only at hd
  unfold stepB at h
  simp only at h
  by_cases hi : i < D.size
  swap
  · rw [if_neg hi] at h; exact absurd h (by simp)
  rw [if_pos hi] at h
  split at h
  · exact absurd h (by simp)
  rename_i par hsc
  obtain ⟨q, hq, hp⟩ := scanB_sound M dsA hm d i hd DL D hR (D.size - 0) 0 false par rfl (by omega) hsc
  rw [List.drop_zero] at hq
  have hpq : par = q := by rw [hp]; cases q <;> rfl
  subst hpq
  obtain ⟨hlen, hsz, hrel⟩ := hR
  have hiL : i < DL.length := by omega
  refine ⟨DL.set i ((DL.getD i []).filter (fun c => cov M (incOf M) c d == ((synd.get! d == 1) != par))), ?_, ?_⟩
  · unfold stepX; simp only; rw [if_pos hiL, hq]
  obtain rfl := (Option.some.inj h).symm
  have he : dsA.getD i 0 < M.m := hm i (by omega)
  have hcov := covT_get M (dsA.getD i 0) d he hd
  simp only [mkPre_m, hcov]
  set t := M.touch.getD (dsA.getD i 0) []
  refine ⟨by rw [List.length_set, Array.size_set!, hlen], by rw [Array.size_set!, hsz], fun j hj => ?_⟩
  rw [Array.size_set!] at hj
  obtain ⟨hDj, hbnd⟩ := hrel j hj
  by_cases hji : j = i
  · subst hji
    have hgs : (D.set! j (if ((synd.get! d == 1) != par) = true then pmask (fun c => cov M (incOf M) c d) t &&& D.getD j 0
        else D.getD j 0 ^^^ (pmask (fun c => cov M (incOf M) c d) t &&& D.getD j 0))).getD j 0 =
        (if ((synd.get! d == 1) != par) = true then pmask (fun c => cov M (incOf M) c d) t &&& D.getD j 0
        else D.getD j 0 ^^^ (pmask (fun c => cov M (incOf M) c d) t &&& D.getD j 0)) := by
      simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, hj]
    rw [hgs, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hiL), List.getElem_set_self]
    rw [Nat.land_comm (pmask _ t)]
    by_cases hk : ((synd.get! d == 1) != par) = true
    · rw [if_pos hk, selB_and, ← hDj]
      refine ⟨?_, Nat.and_lt_two_pow _ (pmask_lt _ t)⟩
      congr 1; funext c; rw [hk]; simp
    · rw [if_neg hk, selB_andnot, ← hDj]
      have hk' : ((synd.get! d == 1) != par) = false := by simpa using hk
      refine ⟨?_, Nat.xor_lt_two_pow hbnd (Nat.and_lt_two_pow _ (pmask_lt _ t))⟩
      congr 1; funext c; rw [hk']; cases cov M (incOf M) c d <;> rfl
  · have hgs : (D.set! i (if ((synd.get! d == 1) != par) = true then pmask (fun c => cov M (incOf M) c d) t &&& D.getD i 0
        else D.getD i 0 ^^^ (pmask (fun c => cov M (incOf M) c d) t &&& D.getD i 0))).getD j 0 = D.getD j 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm hji]
    rw [hgs]
    refine ⟨?_, hbnd⟩
    rw [← hDj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hji]

include hm in
lemma stepsB_sound (synd : ByteArray) : ∀ (steps : List (Nat × Nat)) (DL : List (List Nat)) (D D' : Array Nat),
    (∀ s ∈ steps, s.1 < M.m) → RelD M dsA DL D → stepsB (mkPre M) synd dsA steps D = some D' →
    ∃ DL', steps.foldlM (stepX M (incOf M) synd) DL = some DL' ∧ RelD M dsA DL' D' := by
  intro steps
  induction steps with
  | nil => intro DL D D' _ hR h; simp only [stepsB, Option.some.injEq] at h; subst h; exact ⟨DL, rfl, hR⟩
  | cons s ss ih =>
    intro DL D D' hs hR h
    simp only [stepsB] at h
    split at h
    · exact absurd h (by simp)
    rename_i D1 h1
    obtain ⟨DL1, hDL1, hR1⟩ := stepB_sound M dsA hm synd s (hs s (List.mem_cons_self ..)) DL D D1 hR h1
    obtain ⟨DL', h', hR'⟩ := ih DL1 D1 D' (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs')) hR1 h
    refine ⟨DL', ?_, hR'⟩
    rw [List.foldlM_cons, hDL1]; exact h'

lemma pick_all {α : Type} (i : Nat) : ∀ (L : List α) (j0 : Nat), j0 + L.length ≤ i → pick i j0 L = L := by
  intro L; induction L with
  | nil => intro j0 _; rfl
  | cons x xs ih =>
    intro j0 h
    simp only [List.length_cons] at h
    rw [pick, if_neg (by omega), ih (j0 + 1) (by omega)]

include hm in
lemma termB_sound (synd : ByteArray) (td : Nat) (htd : td < M.m) (DL : List (List Nat)) (D : Array Nat)
    (hR : RelD M dsA DL D) (h : termB (mkPre M) synd dsA D td = true) : termX M (incOf M) synd DL td = true := by
  unfold termB at h
  split at h
  · exact absurd h (by simp)
  rename_i par hsc
  obtain ⟨q, hq, hp⟩ := scanB_sound M dsA hm td D.size htd DL D hR (D.size - 0) 0 false par rfl (by omega) hsc
  rw [List.drop_zero, scanFix_eq, pick_all D.size DL 0 (by rw [hR.1]; omega)] at hq
  have hpq : par = q := by rw [hp]; cases q <;> rfl
  subst hpq
  split at hq
  · rename_i hall
    obtain rfl := (Option.some.inj hq).symm
    unfold termX
    rw [hall, Bool.true_and, ← foldr_xor_eq]
    exact h
  · exact absurd hq (by simp)

end

theorem wipeB_sound (M : Mx) (st : St1) (ds : List Nat) (steps : List (Nat × Nat)) (td : Nat)
    (hds : ∀ d ∈ ds, d < M.m) (h : wipeB (mkPre M) M st ds steps td = true) :
    wipeX M (incOf M) st ds steps td = true := by
  unfold wipeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, mkPre_m] at h
  obtain ⟨⟨htd, hst⟩, h⟩ := h
  have hst' : ∀ s ∈ steps, s.1 < M.m := fun s hs => of_decide_eq_true (List.all_eq_true.mp hst s hs)
  set dsA := ds.toArray
  have hdsA : ∀ j, dsA.getD j 0 = ds.getD j 0 := by
    intro j; simp [dsA, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hm : ∀ j < dsA.size, dsA.getD j 0 < M.m := by
    intro j hj; rw [hdsA]; simp only [dsA, List.size_toArray] at hj
    rw [List.getD_eq_getElem _ _ hj]; exact hds _ (List.getElem_mem hj)
  set D0 := dsA.map (fun e => availMask st.avail (M.touch.getD e []) 1 0)
  set DL0 := ds.map (fun d => (M.touch.getD d []).filter (fun c => st.avail.get! c == 1))
  have hR0 : RelD M dsA DL0 D0 := by
    refine ⟨by simp [DL0, D0, dsA], by simp [D0], fun j hj => ?_⟩
    have hj' : j < ds.length := by simpa [D0, dsA] using hj
    have hD0 : D0.getD j 0 = availMask st.avail (M.touch.getD (dsA.getD j 0) []) 1 0 := by
      simp [D0, dsA, Array.getD_eq_getD_getElem?, hj']
    rw [hD0, availMask_eq, Nat.zero_add, Nat.one_mul]
    refine ⟨?_, pmask_lt _ _⟩
    rw [selB_pmask, hdsA, List.getD_eq_getElem _ _ hj']
    simp [DL0, List.getD_eq_getElem?_getD, hj']
  unfold wipeX
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨htd, List.all_eq_true.mpr (fun s hs => decide_eq_true (hst' s hs))⟩, ?_⟩
  split at h
  · exact absurd h (by simp)
  rename_i D hD
  obtain ⟨DL, hDL, hR⟩ := stepsB_sound M dsA hm st.synd steps DL0 D0 D hst' hR0 hD
  rw [hDL]
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    obtain ⟨j, hj, hj0⟩ := Array.any_eq_true.mp h
    obtain ⟨hlen, -, hrel⟩ := hR
    have hDj : DL.getD j [] = [] := by
      rw [(hrel j hj).1, getD_arr D j hj, beq_iff_eq.mp hj0, selB_zero]
    have hjL : j < DL.length := by omega
    rw [List.getD_eq_getElem _ _ hjL] at hDj
    exact List.any_eq_true.mpr ⟨DL[j], List.getElem_mem hjL, by rw [hDj]; rfl⟩
  · right; exact termB_sound M dsA hm st.synd td htd DL D hR h

end CDCert.TwoLevel.ExecF
