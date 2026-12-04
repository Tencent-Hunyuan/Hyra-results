import Formal.LocalProgramMaps

namespace HYM072.PortableFormula
open Circuit PolynomialMaps Encoding
variable {A : Format}

theorem local_program_map {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))} (access : TableAccess A R T) :
    Maps A (sequence gate) (fun x => (T x).reversibleProgram) := by
  sorry


theorem record_writer : Maps gate raw (fun g => gateRecordField.write g.record) := by
  sorry


theorem verifier_writer {n r l : A.Val→ℕ} {gs : A.Val→List Gate}
    (N : Maps A natural n) (R : Maps A natural r) (L : Maps A natural l) (G : Maps A (sequence gate) gs) :
    Maps A verifierFormat (fun x => ⟨n x,r x,l x,gs x⟩) := by
  sorry

end HYM072.PortableFormula
