import V3Fast32Direct
import V3Fast32LeafCursorProof
import Mathlib.Tactic

namespace CDCert.V3.Fast32
theorem selectBounded_eq {m n : Nat} (P : Pre m n) (w : Nat) (c : Fin n)
    (s : State m) (hcap : w < s.chosenBuf.size) :
    selectBounded P w c s hcap = select P w c s := by
  cases s
  simp [selectBounded, select, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hcap]

theorem direct_cursor_add (p inc : UInt32) (h : p.toNat + inc.toNat < 2 ^ 32) :
    (p + inc).toNat = p.toNat + inc.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

section
variable {m n : Nat} (P : Pre m n) (data : ByteArray)
  (W : Nat) (G : Array (Array Nat)) (out : List (List Nat))

mutual
/-- The monomorphic engine changes only callback passing, not execution. -/
theorem nodeDirect_eq (hsz : data.size < 2 ^ 31) (hm : m ≤ 192) (fuel w : Nat) (s : State m) :
    nodeDirect P data W G out hsz fuel w s =
      node P data (leaf P W G out data) fuel w s := by
  rw [nodeDirect, node]
  simp only
  set sb := bump s
  by_cases hok : (!sb.ok) = true
  · simp only [if_pos hok]
  simp only [if_neg hok]
  by_cases hpos : sb.pos.toNat < data.size
  swap
  · simp only [dif_neg hpos]
  simp only [dif_pos hpos]
  by_cases htag : (data[sb.pos.toNat] == 66) = true
  swap
  · simp only [if_neg htag]
    exact leafCursorCore_eq P W G out data hsz hm w sb
  simp only [if_pos htag]
  have hp1 : (sb.pos + 1).toNat = sb.pos.toNat + 1 :=
    direct_cursor_add sb.pos 1 (by change sb.pos.toNat + 1 < 2 ^ 32; omega)
  simp only [hp1]
  by_cases hp : sb.pos.toNat + 1 < data.size
  swap
  · simp only [dif_neg hp]
  simp only [dif_pos hp]
  split_ifs <;> try rfl
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only
    have hp2 : sb.pos + 1 + 1 = (sb.pos.toNat + 1 + 1).toUInt32 := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (sb.pos + 1 + 1).toNat = _
      rw [direct_cursor_add (sb.pos + 1) 1 (by change (sb.pos + 1).toNat + 1 < 2 ^ 32; omega), hp1]
      change sb.pos.toNat + 1 + 1 = (sb.pos.toNat + 1 + 1) % (2 ^ 32)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hp2, kidsDirect_eq hsz hm]
termination_by (fuel, 0)

theorem kidsDirect_eq (hsz : data.size < 2 ^ 31) (hm : m ≤ 192) (fuel w : Nat) (row : Array (Fin n))
    (mask : UInt32) (k : Nat) (s : State m) :
    kidsDirect P data W G out hsz fuel w row mask k s =
      kids P data (leaf P W G out data) fuel w row mask k s := by
  rw [kidsDirect, kids]
  by_cases hk : k < row.size
  swap
  · simp only [dif_neg hk]
  simp only [dif_pos hk]
  by_cases hz : (mask == 0) = true
  · simp only [if_pos hz]
  simp only [if_neg hz]
  by_cases hb : ((mask &&& 1) != 0) = true
  swap
  · simp only [if_neg hb]
    exact kidsDirect_eq hsz hm fuel w row (mask >>> 1) (k + 1) s
  simp only [if_pos hb]
  by_cases hcap : w < s.chosenBuf.size
  swap
  · simp only [dif_neg hcap, if_neg hcap]
  simp only [dif_pos hcap, if_pos hcap, selectBounded_eq]
  rw [nodeDirect_eq hsz hm]
  split_ifs
  · exact kidsDirect_eq hsz hm fuel w row (mask >>> 1) (k + 1) _
  · rfl
termination_by (fuel, row.size + 1 - k)
end
end

#print axioms selectBounded_eq
#print axioms nodeDirect_eq
#print axioms kidsDirect_eq
end CDCert.V3.Fast32
