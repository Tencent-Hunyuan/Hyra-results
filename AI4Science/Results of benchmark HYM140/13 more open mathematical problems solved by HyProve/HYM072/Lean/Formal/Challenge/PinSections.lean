import Formal.PinSections

namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightSummary WeightedRecords Polynomial

theorem chunk_width {α : Type} (xs : List α) (w : α→Bits) (B : ℕ)
    (cap : ∀ e∈xs,(w e).length≤B) : (xs.flatMap w).length≤xs.length*B := by
  sorry


theorem member_width (p : Bool) (xs : List Entry) (rest : Bits) (B : ℕ)
    (raw : (xs.flatMap (code p)++rest).length≤B) (e : Entry) (h : e∈xs) : (code p e).length≤B := by
  sorry


theorem weighted_prefix_fold (p : Bool) (body : Action R) (F : Polynomial ℕ) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (xs : List Entry) (rest cnt : Bits) (banks : List Entry→Base) (B : ℕ),
    value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code p)++rest).length≤B →
    (∀ j i, (banks (xs.take j) i).length≤B) →
    (∀ (ys : List Entry) (t : Bits) (e : Entry) (K : ℕ), (∀ i,(parts p (banks ys) t e i).length≤K) →
      Runs body (parts p (banks ys) t e) (parts p (banks (ys++[e])) t e) (F.eval K)) →
    Runs a (clean (banks []) (xs.flatMap (code p)++rest) cnt) (clean (banks xs) rest []) (P.eval B) := by
  sorry


theorem pin_field_list : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (n B : ℕ) (b : Base) (xs : List Entry) (rest cnt : Bits),
    n≤B → value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code false)++rest).length≤B →
    (∀ i,(b i).length≤B) → value (b .times)=n → b .tmp=[] →
    Runs a (clean (afterSingles b n []) (xs.flatMap (code false)++rest) cnt) (clean (afterSingles b n xs) rest []) (P.eval B) := by
  sorry


theorem pin_bond_list : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (B : ℕ) (b : Base) (xs : List Entry) (rest cnt : Bits),
    value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code true)++rest).length≤B →
    (∀ i,(b i).length≤B) → b .tmp=[] →
    Runs a (clean b (xs.flatMap (code true)++rest) cnt) (clean (BondBase b xs) rest []) (P.eval B) := by
  sorry

end HYM072.PinRows
