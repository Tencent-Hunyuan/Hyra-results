import Formal.PlainRecordFold

namespace HYM072.AssemblyInput
open Encoding PortGridScan RegisterAction BitArithmetic Polynomial

theorem plain_section_bytes (z : OccWire) :
    afterQubits z=uint (oneLabels z.2.1).length++((oneLabels z.2.1).flatMap (entryBytes false)++rightList z) ∧
    rightList z=uint z.2.2.1.length++(z.2.2.1.flatMap (entryBytes true)++thresholds z) := by
  sorry


theorem parse_label_eval (p : Bool) (b : Bank) (q : EdgeLabel) (t : Bits) :
    straightEval (parseLabel p) (start (cursor b (entryBytes p q++t)))=some (start (withLabel p (cursor b t) q)) := by
  sorry


theorem plain_label_fold (p : Bool) (body : Action R) (C : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,
    ∀ (xs : List EdgeLabel) (rest cnt : Bits) (b : ℕ → Bank) (B : ℕ),
    value cnt=xs.length → cnt.length≤B → xs.length≤B →
    (∀ j,j≤xs.length → ∀ i,(start (cursor (b j) (remainder p xs rest j)) i).length≤B) →
    (∀ j (h : j<xs.length),Runs body (start (withLabel p (cursor (b j) (remainder p xs rest (j+1))) xs[j]))
      (start (withLabel p (cursor (b (j+1)) (remainder p xs rest (j+1))) xs[j])) (C.eval B)) →
    (∀ j,j≤xs.length → b j (workKey .u)=[] ∧ b j (workKey .v)=[]) →
    Runs a (state (cursor (b 0) (xs.flatMap (entryBytes p)++rest)) cnt 0 0)
      (start (cursor (b xs.length) rest)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
