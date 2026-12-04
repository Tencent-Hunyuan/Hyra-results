import Formal.TIMBits

namespace HYM072
open Encoding

theorem signed_description_encoding {n : ℕ} (p : PauliListing n) (a b : ℚ) (A H : ℕ) (size : n≤A) (ab : a<b)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (ginv : 1/(b-a)≤A)
    (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A)
    (af : ∀ z∈p.fields,FitsRat z.1 H) (az : ∀ z∈p.bonds,FitsRat z.1 H) (aa : FitsRat a H) (bb : FitsRat b H) :
    let z := signedDescription p a b
    (weightedField.write (boundedWeightWire z.listing z.lower z.upper)).length≤timEncodingBound A H := by
  sorry

end HYM072
