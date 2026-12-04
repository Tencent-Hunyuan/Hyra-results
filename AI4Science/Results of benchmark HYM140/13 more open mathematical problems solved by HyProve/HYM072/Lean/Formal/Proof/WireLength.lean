import Formal.WireLength
import Formal.Proof.Wire
import Mathlib.Tactic
namespace HYM072
namespace Encoding

theorem fraction_decode_exact : fracField.Exact := by
  intro w q t h
  cases w with
  | nil => contradiction
  | cons sign w =>
    cases hn : readUInt w with
    | none => simp [fracField,readFraction,hn] at h
    | some p =>
      obtain ⟨n,u⟩ := p
      cases hd : readUInt u with
      | none => simp [fracField,readFraction,hn,hd] at h
      | some p =>
        obtain ⟨d,v⟩ := p
        by_cases hp : 0<d
        · simp [fracField,readFraction,hn,hd,hp] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [uint_decode_exact _ _ _ hn,uint_decode_exact _ _ _ hd]
          simp [fracField,Fraction.bits]
        · simp [fracField,readFraction,hn,hd,hp] at h

theorem field_pair_exact {a : Field α} {b : Field β} (ha : a.Exact) (hb : b.Exact) :
    (a.pair b).Exact := by
  rintro w ⟨x,y⟩ t h
  cases he : a.read w with
  | none => simp [Field.pair,he] at h
  | some p =>
    obtain ⟨x',u⟩ := p
    cases hf : b.read u with
    | none => simp [Field.pair,he,hf] at h
    | some p =>
      obtain ⟨y',v⟩ := p
      simp [Field.pair, he,hf] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      simp [ha _ _ _ he,hb _ _ _ hf,Field.pair,List.append_assoc]

private theorem items_exact {a : Field α} (ha : a.Exact) (k : ℕ) (w : Bits)
    (xs : List α) (t : Bits) (h : readItems a k w = some (xs,t)) :
    xs.length=k ∧ w=xs.flatMap a.write ++ t := by
  induction k generalizing xs w with
  | zero => simp [readItems] at h; obtain ⟨rfl,rfl⟩ := h; simp
  | succ k ih =>
    cases he : a.read w with
    | none => simp [readItems,he] at h
    | some p =>
      obtain ⟨x,u⟩ := p
      cases hf : readItems a k u with
      | none => simp [readItems,he,hf] at h
      | some p =>
        obtain ⟨ys,v⟩ := p
        simp [readItems,he,hf] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hlen,heq⟩ := ih _ _ hf
        simp [ha _ _ _ he,heq,hlen]

theorem field_list_exact {a : Field α} (ha : a.Exact) : a.list.Exact := by
  intro w xs t h
  cases he : readUInt w with
  | none => simp [Field.list,he] at h
  | some p =>
    obtain ⟨k,u⟩ := p
    by_cases ok : k ≤ u.length
    · simp [Field.list,he,ok] at h
      obtain ⟨hlen,hu⟩ := items_exact ha _ _ _ _ h
      rw [uint_decode_exact _ _ _ he,← hlen,hu]
      simp [Field.list]
    · simp [Field.list,he,ok] at h

theorem weighted_exact : weightedField.Exact := by
  have ui : intField.Exact := uint_decode_exact
  have un : unaryField.Exact := unary_decode_exact
  exact field_pair_exact un (field_pair_exact (field_list_exact (field_pair_exact fraction_decode_exact ui))
    (field_pair_exact (field_list_exact (field_pair_exact fraction_decode_exact (field_pair_exact ui ui)))
    (field_pair_exact fraction_decode_exact fraction_decode_exact)))

theorem decode_exact {a : Field α} (ha : a.Exact) (x : α) (w : Bits) (h : a.decode w = some x) :
    w = a.write x := by
  cases he : a.read w with
  | none => simp [Field.decode,he] at h
  | some p =>
    obtain ⟨y,t⟩ := p
    cases t with
    | cons b t => simp [Field.decode,he] at h
    | nil =>
      simp [Field.decode,he] at h
      simpa [h] using ha _ _ _ he

theorem weighted_raw_counts (w : Bits) (z : WireInstance (Fraction × ℕ) (Fraction × EdgeLabel))
    (h : weightedField.decode w = some z) : z.1 ≤ w.length ∧ z.2.1.length+z.2.2.1.length ≤ w.length := by
  rw [decode_exact weighted_exact _ _ h]
  rcases z with ⟨n,as,zs,a,b⟩
  have positive {α β : Type} (f : Field β) (xs : List (Fraction × β)) :
      xs.length ≤ (xs.flatMap (fracField.pair f).write).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons,List.length_append]
      have hh : 0 < ((fracField.pair f).write x).length := by simp [Field.pair,fracField,Fraction.bits]
      omega
  have h₁ := positive (α := ℕ) intField as
  have h₂ := positive (α := ℕ) edgeField zs
  simp only [weightedField, instanceField, Field.pair, Field.list, unaryField, unarySize,
    List.length_append, List.length_replicate, List.length_singleton] at *
  omega
end Encoding
end HYM072
