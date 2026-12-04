import Formal.Encoding
import Mathlib.Tactic
namespace HYM072
namespace Encoding

theorem unpack_payload (n : ℕ) : unpack (payload n) = n := by
  by_cases hn : n=0
  · subst n; decide
  · simp only [payload,if_neg hn,unpack,List.reverse_reverse,List.map_map]
    have h : ((Nat.digits 2 n).map (Bool.toNat ∘ (· == 1))) = Nat.digits 2 n := by
      conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
      apply List.map_congr_left
      intro x hx
      have := Nat.digits_lt_base (by decide : 1 < 2) hx
      interval_cases x <;> rfl
    rw [h,Nat.ofDigits_digits]

theorem read_unary_code (n : ℕ) (w : Bits) : readUnary (unarySize n ++ w) = some (n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readUnary (unarySize n ++ w)).map _ = _
    rw [ih]; rfl

theorem read_uint_code (n : ℕ) (w : Bits) : readUInt (uint n ++ w) = some (n,w) := by
  simp [uint,readUInt,List.append_assoc,read_unary_code,unpack_payload]

theorem read_fraction_code (r : Fraction) (w : Bits) :
    readFraction (r.bits ++ w) = some (r,w) := by
  cases r with
  | mk sign n d pos =>
    simp [Fraction.bits,List.append_assoc,readFraction, read_uint_code,pos]

theorem unary_decode_exact (w : Bits) (n : ℕ) (t : Bits) (h : readUnary w = some (n,t)) :
    w = unarySize n ++ t := by
  induction w generalizing n with
  | nil => simp [readUnary] at h
  | cons b w ih =>
    cases b with
    | false => simp [readUnary] at h; obtain ⟨rfl,rfl⟩ := h; rfl
    | true =>
      cases eq : readUnary w with
      | none => simp [readUnary,eq] at h
      | some p =>
        obtain ⟨m,u⟩ := p
        simp [readUnary,eq] at h
        obtain ⟨rfl,rfl⟩ := h
        simpa [unarySize,List.replicate_succ] using congrArg (true :: ·) (ih m eq)

theorem uint_decode_exact (w : Bits) (n : ℕ) (t : Bits) (h : readUInt w = some (n,t)) :
    w = uint n ++ t := by
  cases eq : readUnary w with
  | none => simp [readUInt,eq] at h
  | some pair =>
    obtain ⟨k,u⟩ := pair
    have hw := unary_decode_exact w k u eq
    simp only [readUInt,eq] at h
    change (if k > u.length then none else if u.take k = payload (unpack (u.take k)) then some (unpack (u.take k),u.drop k) else none) = some (n,t) at h

    split at h
    · contradiction
    split at h
    next hp =>
      obtain ⟨rfl,rfl⟩ := Option.some.inj h
      have hk : (payload (unpack (u.take k))).length = k := by
        rw [← hp,List.length_take]; omega
      rw [hw,uint,hk,← hp,List.append_assoc,List.take_append_drop]
    next => contradiction

end Encoding
end HYM072
