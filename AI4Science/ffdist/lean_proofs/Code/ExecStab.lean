/- Proofs of Q1 (Stmt_basisExec), Q4 (Stmt_cssExec), Q5 (Stmt_witnessExec). -/
import Code.ExecBits

open Matrix BigOperators
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert CDCert.Code.Exec

lemma getD_mem_toList {α : Type*} (a : Array α) (d : α) {i : ℕ} (h : i < a.size) : a.getD i d ∈ a.toList := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
  exact Array.getElem_mem_toList h

lemma wf_parts {I : Inst} (h : I.wf = true) :
    (∀ a < I.gens.size, (I.gens.getD a pb0).x < 2 ^ I.n ∧ (I.gens.getD a pb0).z < 2 ^ I.n) ∧
    (∀ j < I.logs.size, (I.logs.getD j pb0).x < 2 ^ I.n ∧ (I.logs.getD j pb0).z < 2 ^ I.n) := by
  unfold Inst.wf at h
  rw [List.all_eq_true] at h
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · have := h _ (List.mem_append_left _ (getD_mem_toList I.gens pb0 ha))
    simpa using this
  · have := h _ (List.mem_append_right _ (getD_mem_toList I.logs pb0 hj))
    simpa using this

lemma getD_map_range {α : Type*} (f : ℕ → α) (d : α) {s j : ℕ} (h : j < s) :
    ((List.range s).map f).toArray.getD j d = f j := by
  rw [Array.getD_eq_getD_getElem?]
  simp [h]

lemma toP_unitB (I : Inst) (i : Fin I.n) (b : Bool) :
    toP I.n (unitB I.n (if b then I.n + i.val else i.val)) = (decode I).unitP i b := by
  cases b
  · simp only [unitB, Bool.false_eq_true, if_false, if_pos i.2]
    ext i' <;> simp [toP, StabCode.unitP, bit_two_pow, bit_zero, Fin.ext_iff, decode] <;> rfl
  · simp only [unitB, if_true, show ¬ (I.n + i.val < I.n) from by omega, if_false, Nat.add_sub_cancel_left]
    ext i' <;> simp [toP, StabCode.unitP, bit_two_pow, bit_zero, Fin.ext_iff, decode] <;> rfl

theorem stmt_basisExec : Stmt_basisExec := by
  intro I B h
  unfold basisOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hcomm⟩, hlog⟩, hUs⟩, hu⟩, hal⟩, hbe⟩, hunit⟩, hYs⟩, hcy⟩ := h
  obtain ⟨hwg, hwl⟩ := wf_parts hwf
  refine ⟨fun a b => ?_, fun j a => ?_, ⟨fun k => ?_, fun i b => ?_, fun j j' => ?_⟩⟩
  · exact symB_false I.n _ _ (hwg b.val b.2).1 (hwg b.val b.2).2 (hcomm a.val a.2 b.val b.2)
  · exact symB_false I.n _ _ (hwg a.val a.2).1 (hwg a.val a.2).2 (hlog j.val j.2 a.val a.2)
  · -- u_k = U_k · S
    have := congrArg (toP I.n) (hu k.val k.2).symm
    show toP I.n (B.u.getD k.val pb0) = ∑ a : Fin I.gens.size, bit (B.U.getD k.val 0) a.val • toP I.n (I.gens.getD a.val pb0)
    rw [this, toP_xorSel]
  · -- the unit decompositions
    have hi : i.val < I.n := i.2
    have ht : (if b then I.n + i.val else i.val) < 2 * I.n := by split_ifs <;> omega
    have := congrArg (toP I.n) (hunit _ ht)
    rw [toP_xorB, toP_xorSel, toP_xorSel, toP_unitB] at this
    exact this.symm
  · -- C · Y = I
    have hj := hcy j.val j.2 j'.val j'.2
    rw [getD_map_range (cRow I B) 0 (show j.val < B.v.size from j.2),
      getD_map_range (yCol I B) 0 (show j'.val < B.v.size from j'.2)] at hj
    set N := I.gens.size + I.logs.size with hN
    have hrange : ∀ w ∈ List.range N, w < N := fun w hw => List.mem_range.mp hw
    have hcr : cRow I B j.val < 2 ^ N := foldl_or_lt _ N _ 0 (by positivity) hrange
    have hyc : yCol I B j'.val < 2 ^ N := foldl_or_lt _ N _ 0 (by positivity) hrange
    have key := parityN_spec (Nat.and_lt_two_pow (cRow I B j.val) hyc)
    have hpar : parityN (cRow I B j.val &&& yCol I B j'.val) = (j.val == j'.val) := hj
    rw [hpar] at key
    have hrhs : (if (j.val == j'.val) = true then (1 : ZMod 2) else 0) = if j = j' then 1 else 0 := by
      by_cases h : j = j'
      · subst h; simp
      · rw [if_neg h, if_neg]; simpa [Fin.ext_iff] using h
    rw [← hrhs, key]
    -- bits of cRow / yCol
    have hbc : ∀ w : ℕ, w < N → bit (cRow I B j.val) w =
        symp (toP I.n (B.v.getD j.val pb0)) (toP I.n (rowB I w)) := by
      intro w hwN
      have hwf' : (rowB I w).x < 2 ^ I.n ∧ (rowB I w).z < 2 ^ I.n := by
        by_cases hw : w < I.gens.size
        · rw [show rowB I w = I.gens.getD w pb0 from if_pos hw]; exact hwg _ hw
        · rw [show rowB I w = I.logs.getD (w - I.gens.size) pb0 from if_neg hw]; exact hwl _ (by omega)
      rw [← symB_spec I.n _ _ hwf'.1 hwf'.2]
      unfold bit cRow
      rw [foldl_or_bits]
      have : w < I.gens.size + I.logs.size := hwN
      simp [this]
    have hby : ∀ w : ℕ, w < N → bit (yCol I B j'.val) w = bit (B.Y.getD w 0) j'.val := by
      intro w hwN
      unfold bit yCol
      rw [foldl_or_bits]
      have : w < I.gens.size + I.logs.size := hwN
      simp [this]
    simp only [bit_and]
    rw [Fin.sum_univ_add, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      have ha : a.val < I.gens.size := a.2
      simp only [Fin.val_castAdd]
      rw [hbc a.val (by omega), hby a.val (by omega), show rowB I a.val = I.gens.getD a.val pb0 from if_pos ha]
      rfl
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      have hb : b.val < I.logs.size := b.2
      simp only [Fin.val_natAdd]
      rw [hbc _ (by omega), hby _ (by omega),
        show rowB I (I.gens.size + b.val) = I.logs.getD b.val pb0 from by
          rw [rowB, if_neg (by omega), Nat.add_sub_cancel_left]]
      rfl

/-! ## Q4, Q5 -/

lemma toP_zero_x (n : ℕ) (P : PB) (h : P.x = 0) : (toP n P).1 = 0 := by
  funext i; simp [toP, h, bit_zero]

lemma toP_zero_z (n : ℕ) (P : PB) (h : P.z = 0) : (toP n P).2 = 0 := by
  funext i; simp [toP, h, bit_zero]

theorem stmt_cssExec : Stmt_cssExec := by
  intro I h a
  unfold cssOK at h
  have := (Array.all_eq_true_iff_forall_mem.mp h) _ (Array.mem_of_getElem? (show I.gens[a.val]? = some (I.gens.getD a.val pb0) by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem a.2]; rfl))
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with hx | hz
  · exact Or.inl (toP_zero_x _ _ hx)
  · exact Or.inr (toP_zero_z _ _ hz)

lemma pwt_toP (n : ℕ) (P : PB) : pwt (toP n P) = pwtB n P := by
  unfold pwt pwtB
  have hnd : ((List.range n).filter (fun i => P.x.testBit i || P.z.testBit i)).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
    List.mem_toFinset, List.mem_filter, List.mem_range, Bool.or_eq_true, toP, bit]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    rcases hx with h | h
    · left; by_contra hc; simp [hc] at h
    · right; by_contra hc; simp [hc] at h
  · rintro ⟨hi, h⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    rcases h with h | h
    · left; simp [h]
    · right; simp [h]

theorem stmt_witnessExec : Stmt_witnessExec := by
  intro I P h
  unfold witnessOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hwf, hx⟩, hz⟩, hgens⟩, hlogs⟩ := h
  obtain ⟨hwg, hwl⟩ := wf_parts hwf
  refine ⟨fun a => ?_, ?_, pwt_toP I.n P⟩
  · have := (Array.all_eq_true_iff_forall_mem.mp hgens) _ (Array.mem_of_getElem? (show I.gens[a.val]? = some (I.gens.getD a.val pb0) by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem a.2]; rfl))
    simp only [Bool.not_eq_true'] at this
    exact symB_false I.n _ _ (hwg a.val a.2).1 (hwg a.val a.2).2 this
  · obtain ⟨L, hL, hs⟩ := Array.any_eq_true'.mp hlogs
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hL
    refine ⟨⟨j, hj⟩, ?_⟩
    have hget : I.logs.getD j pb0 = I.logs[j] := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]; rfl
    have := symB_true I.n P (I.logs.getD j pb0) (hwl j hj).1 (hwl j hj).2 (by rw [hget]; exact hs)
    show symp (toP I.n P) (toP I.n (I.logs.getD j pb0)) ≠ 0
    rw [this]; decide

end CDCert.Code
