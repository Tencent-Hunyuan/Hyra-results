import Formal.Wire
import Formal.Proof.Encoding
import Mathlib.Tactic
namespace HYM072
namespace Encoding

theorem field_pair_lawful {a : Field α} {b : Field β} (ha : a.Lawful) (hb : b.Lawful) :
    (a.pair b).Lawful := by
  rintro ⟨x,y⟩ t
  simp [Field.pair,List.append_assoc,ha x,hb y]

private theorem field_items_lawful {a : Field α} (ha : a.Lawful) (xs : List α) (w : Bits) :
    readItems a xs.length (xs.flatMap a.write ++ w) = some (xs,w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readItems,List.append_assoc,ha x,ih]

private theorem field_items_length {a : Field α} (ha : a.NonemptyCode) (xs : List α) :
    xs.length ≤ (xs.flatMap a.write).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.length_cons,List.flatMap_cons,List.length_append]; have := ha x; omega

theorem field_list_lawful {a : Field α} (ha : a.Lawful) (hp : a.NonemptyCode) :
    a.list.Lawful := by
  intro xs w
  have h : xs.length ≤ (xs.flatMap a.write ++ w).length := by
    rw [List.length_append]; exact (field_items_length hp xs).trans (Nat.le_add_right ..)
  simp only [Field.list,List.append_assoc,read_uint_code]
  change (if xs.length ≤ (xs.flatMap a.write ++ w).length then
    readItems a xs.length (xs.flatMap a.write ++ w) else none) = _
  rw [if_pos h,field_items_lawful ha]

theorem decode_written {a : Field α} (ha : a.Lawful) (x : α) : a.decode (a.write x) = some x := by
  have h := ha x []
  simp at h
  simp [Field.decode,h]

private theorem int_nonempty : intField.NonemptyCode := by
  intro x; simp [intField,uint,unarySize]
private theorem frac_nonempty : fracField.NonemptyCode := by
  intro x; simp [fracField,Fraction.bits]
private theorem pair_nonempty {a : Field α} {b : Field β} (ha : a.NonemptyCode) :
    (a.pair b).NonemptyCode := by
  rintro ⟨x,y⟩; simp [Field.pair]; exact Or.inl (ha x)

private theorem inst_lawful {a : Field α} {b : Field β} (ha : a.Lawful) (hb : b.Lawful)
    (ap : a.NonemptyCode) (bp : b.NonemptyCode) : (instanceField a b).Lawful := by
  exact field_pair_lawful read_unary_code (field_pair_lawful (field_list_lawful ha ap)
    (field_pair_lawful (field_list_lawful hb bp) (field_pair_lawful read_fraction_code read_fraction_code)))

theorem occurrence_codec : occField.Lawful := by
  apply inst_lawful (a := intField) (b := edgeField) read_uint_code
    (field_pair_lawful read_uint_code read_uint_code) int_nonempty (pair_nonempty int_nonempty)

theorem weighted_codec : weightedField.Lawful := by
  exact inst_lawful (field_pair_lawful read_fraction_code read_uint_code)
    (field_pair_lawful read_fraction_code (field_pair_lawful read_uint_code read_uint_code))
    (pair_nonempty frac_nonempty) (pair_nonempty frac_nonempty)

theorem graph_codec : graphField.Lawful := by
  exact field_pair_lawful read_unary_code (field_pair_lawful
    (field_list_lawful (field_pair_lawful read_uint_code read_uint_code) (pair_nonempty int_nonempty))
    (field_pair_lawful read_fraction_code read_fraction_code))
end Encoding
end HYM072
