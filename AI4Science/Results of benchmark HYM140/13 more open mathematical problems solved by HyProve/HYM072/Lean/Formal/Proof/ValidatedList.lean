import Formal.ValidatedList
import Mathlib.Tactic
namespace HYM072
namespace CountedReader
open Encoding

private theorem skip_spec (f : Encoding.Field A) (ok : A → Bool) (k : ℕ) (w r : Bits) :
    skip (itemTail f ok) k w=some r ↔ ∃ xs,readItems f k w=some (xs,r) ∧ xs.all ok=true := by
  induction k generalizing w with
  | zero => simp [skip,readItems]
  | succ k ih =>
    cases e : f.read w with
    | none => simp [skip,itemTail,readItems,e]
    | some pair =>
      obtain ⟨a,t⟩ := pair
      cases b : ok a with
      | false =>
        cases h : readItems f k t with
        | none => simp [skip,itemTail,readItems,e,b,h]
        | some z => obtain ⟨xs,v⟩ := z; simp [skip,itemTail,readItems,e,b,h]
      | true =>
        simp only [skip,itemTail,e,Option.bind_some,b,ite_true,readItems,bind,pure] 
        rw [ih]
        cases h : readItems f k t with
        | none => simp
        | some z => obtain ⟨xs,v⟩ := z; simp [b]

theorem skip_consumption (one : Bits → Option Bits) (h : ∀ w r,one w=some r → r.length<w.length)
    (k : ℕ) (w r : Bits) (parsed : skip one k w=some r) : k+r.length≤w.length := by
  induction k generalizing w with
  | zero => simp [skip] at parsed; simp [parsed]
  | succ k ih =>
    cases e : one w with
    | none => simp [skip,e] at parsed
    | some t =>
      have tail : skip one k t=some r := by simpa [skip,e] using parsed
      have := ih t tail; have := h w t e; omega

/-- The binary-counted parser agrees with the wire format, including its length cap. -/
theorem validated_list_tail (f : Encoding.Field A) (ok : A → Bool)
    (consumes : ∀ w r,itemTail f ok w=some r → r.length<w.length) (w r : Bits) :
    listTail f ok w=some r ↔ ∃ xs,f.list.read w=some (xs,r) ∧ xs.all ok=true := by
  cases e : readUInt w with
  | none => simp [listTail,Encoding.Field.list,e]
  | some pair =>
    obtain ⟨k,t⟩ := pair
    by_cases fit : k≤t.length
    · simpa [listTail,Encoding.Field.list,e,fit] using skip_spec f ok k t r
    · have reject : skip (itemTail f ok) k t≠some r := by
        intro eq; have h := skip_consumption _ consumes k t r eq; omega
      simp [listTail,Encoding.Field.list,e,fit,reject]

end CountedReader
end HYM072
