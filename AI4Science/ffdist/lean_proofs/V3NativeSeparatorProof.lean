/- Soundness of the fixed-byte equality packing plus XOR separator rule. -/
import V3NativePackProof
import V3NativeRowSum

open Matrix

namespace CDCert.V3.Native
open CDCert Fast TwoLevel

 theorem maskAt_bit_row (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (d e : Fin E.m) (c : Fin E.n) (i : Nat)
    (hi : i < (P.touch.getD d.val #[]).size)
    (heq : (P.touch.getD d.val #[]).getD i 0 = c.val) :
    (maskAt P d.val e.val).testBit i = decide (E.toMat.H e c ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [hp.mask_spec d.val d.isLt e.val e.isLt i, decide_eq_true_eq]
  simp only [hi, true_and, heq, touch_mem_H E hwf e c]
  exact ⟨fun h => h ▸ one_ne_zero, zmod2_ne_zero⟩

 theorem xorMaskBytes_bit_row (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (data : ByteArray) (width base count : Nat)
    (hids : ∀ j < count, idAt data width base j < E.m)
    (d : Fin E.m) (c : Fin E.n) (i : Nat)
    (hi : i < (P.touch.getD d.val #[]).size)
    (heq : (P.touch.getD d.val #[]).getD i 0 = c.val) :
    (xorMaskBytes P data width base d.val count).testBit i =
      decide (xorRowBytes E data width base count c ≠ 0) := by
  induction count with
  | zero => simp [xorMaskBytes, xorRowBytes]
  | succ j ih =>
    have hd := hids j (by omega)
    rw [xorMaskBytes, Nat.testBit_xor, xorRowBytes, Pi.add_apply,
      Cols.zmod2_add_ne, ih (fun k hk => hids k (by omega))]
    congr 1
    rw [detectorRow, dif_pos hd]
    exact maskAt_bit_row E hwf P hp d ⟨_, hd⟩ c i hi heq

 theorem xorMask_zero_row (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) {sel avail : Finset (Fin E.n)} (s : State)
    (hr : Inv E P sel avail s) (data : ByteArray) (width base count : Nat)
    (hids : ∀ j < count, idAt data width base j < E.m) (d : Fin E.m)
    (hz : xorMaskBytes P data width base d.val count &&& s.loc.getD d.val 0 = 0) :
    ∀ c ∈ avail, E.toMat.H d c = 1 → xorRowBytes E data width base count c = 0 := by
  intro c hc hdc
  have hcd := (touch_mem_H E hwf d c).mpr hdc
  rw [← hp.touch_get d.val] at hcd
  obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hcd
  have his : i < (P.touch.getD d.val #[]).size := by simpa using hi
  have heq : (P.touch.getD d.val #[]).getD i 0 = c.val := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem his]
    exact hic
  have hd : d.val < P.touch.size := by rw [hp.touch_size]; exact d.isLt
  have hl := hr.2.2 d.val hd i
  have ha : s.avail.get! c.val = 1 := by
    have hh := hr.1.1.2.2.2.1 c
    simpa only [toExec, if_pos hc] using hh
  have hl' : (s.loc.getD d.val 0).testBit i = true := by
    rw [hl, heq, ha]
    simp only [his, decide_true, Bool.true_and, beq_self_eq_true]
  have hh := congrArg (fun x : Nat => x.testBit i) hz
  rw [Nat.testBit_and, hl', Bool.and_true, Nat.zero_testBit,
    xorMaskBytes_bit_row E hwf P hp data width base count hids d c i his heq] at hh
  exact not_ne_iff.mp (of_decide_eq_false hh)

 theorem separatorBytes_spec (P : Pre) (s : State) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat)
    (h : separatorBytes P s data width packedBase separatorBase separatorCount count = true) :
    ∀ j < count,
      xorMaskBytes P data width separatorBase (idAt data width packedBase j) separatorCount &&&
        s.loc.getD (idAt data width packedBase j) 0 = 0 := by
  induction count with
  | zero => intro j hj; omega
  | succ count ih =>
    simp only [separatorBytes, Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases he : j = count
    · simpa [he] using h.1
    · exact ih h.2 j (by omega)

 theorem separatorBytes_noCompletion (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) {sel avail : Finset (Fin E.n)} (s : State)
    (hr : Inv E P sel avail s) (data : ByteArray)
    (width packedBase separatorBase separatorCount count remaining : Nat)
    (hpack : packBytes P s data width packedBase count = true)
    (hids : idsInRange E.m data width separatorBase separatorCount = true)
    (hodd : xorSyndBytes s data width separatorBase separatorCount = true)
    (hsep : separatorBytes P s data width packedBase separatorBase separatorCount count = true)
    (hbudget : remaining ≤ count) : NoCompletion E.toMat sel avail remaining := by
  obtain ⟨hrange, hpairs⟩ := packBytes_spec P s data width packedBase count hpack
  have hrangeE : ∀ j < count, idAt data width packedBase j < E.m := by
    intro j hj
    have := (hrange j hj).1
    simpa only [hp.m_eq, ofCols] using this
  let det : Fin count → Fin E.m := fun i => ⟨idAt data width packedBase i.val, hrangeE i.val i.isLt⟩
  have hsepids := idsInRange_spec E.m data width separatorBase separatorCount hids
  apply separator_noCompletion E.toMat sel avail count remaining det
    (xorRowBytes E data width separatorBase separatorCount)
  · intro i
    have hs := (hrange i.val i.isLt).2
    have hb := syndrome_bit E s hr.1 (det i).val (det i).isLt
    rw [show s.synd.get! (det i).val = 1 from hs, beq_self_eq_true] at hb
    exact of_decide_eq_true hb.symm
  · intro i j hij c hc hdi hdj
    by_cases hlt : i.val < j.val
    · exact mask_zero_disjoint E hwf P hp s hr (det j) (det i)
        (hpairs j.val j.isLt i.val hlt).2 c hc hdj hdi
    · have hji : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      exact mask_zero_disjoint E hwf P hp s hr (det i) (det j)
        (hpairs i.val i.isLt j.val hji).2 c hc hdi hdj
  · exact xorRowBytes_odd E s hr.1 data width separatorBase separatorCount hsepids hodd
  · exact xorRowBytes_closed E data width separatorBase separatorCount
  · intro i c hc hdc
    exact xorMask_zero_row E hwf P hp s hr data width separatorBase separatorCount hsepids (det i)
      (separatorBytes_spec P s data width packedBase separatorBase separatorCount count hsep i.val i.isLt)
      c hc hdc
  · exact hbudget

 theorem separatorBytes_good1 (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (W : Nat) (G : List (Equiv.Perm (Fin E.n)))
    (out : Finset (Finset (Fin E.n))) {sel avail : Finset (Fin E.n)} (s : State)
    (hr : Inv E P sel avail s) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat)
    (hpack : packBytes P s data width packedBase count = true)
    (hids : idsInRange E.m data width separatorBase separatorCount = true)
    (hodd : xorSyndBytes s data width separatorBase separatorCount = true)
    (hsep : separatorBytes P s data width packedBase separatorBase separatorCount count = true)
    (hbudget : W - sel.card ≤ count) : Good1 E.toMat W G out sel avail :=
  noCompletion_good1 E.toMat W G out sel avail
    (separatorBytes_noCompletion E hwf P hp s hr data width packedBase separatorBase separatorCount count
      (W - sel.card) hpack hids hodd hsep hbudget)

#print axioms xorMaskBytes_bit_row
#print axioms separatorBytes_noCompletion
#print axioms separatorBytes_good1

end CDCert.V3.Native
