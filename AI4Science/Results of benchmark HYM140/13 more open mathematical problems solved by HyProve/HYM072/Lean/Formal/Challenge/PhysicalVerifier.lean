import Formal.PhysicalVerifier

namespace HYM072
open Circuit

theorem fixed_bank_initialization (B : ℕ) (v : VerifierCode) (fit : v.Fits B)
    (q : BankConfig v.witnesses v.coins v.selectors) (w : IdleWitness B v → Bool) (c : IdleCoin B v → Bool) :
    ∀ i, i<B → paddedInput B v q w c (verifierWire B v i)=bankInitial q i := by
  sorry


theorem physical_padding_action (B : ℕ) (v : VerifierCode) (fit : v.Fits B) :
    physicalPaddedAction B v=spectatorProgram v.action := by
  sorry


theorem physical_padding_peak (B : ℕ) (v : VerifierCode) (fit : v.Fits B) :
    matrixPeak (programAcceptance (physicalPaddedAction B v))=v.peak := by
  sorry

end HYM072
