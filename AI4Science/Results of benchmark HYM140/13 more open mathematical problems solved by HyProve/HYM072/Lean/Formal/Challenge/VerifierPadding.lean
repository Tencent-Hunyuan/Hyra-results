import Formal.VerifierPadding

namespace HYM072
open Matrix
open scoped Kronecker
variable {W C D E : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype E] [DecidableEq E] [Nonempty E]

theorem idle_register_acceptance (p : Bool × (W×C)→Bool × (W×C)) :
    programAcceptance (spectatorProgram (D:=D) (E:=E) p)=programAcceptance p ⊗ₖ (1 : Matrix D D ℂ) := by
  sorry


theorem idle_register_peak (p : Bool × (W×C)→Bool × (W×C)) :
    matrixPeak (programAcceptance (spectatorProgram (D:=D) (E:=E) p))=matrixPeak (programAcceptance p) := by
  sorry


theorem uniform_padded_action (v : VerifierCode) (B : ℕ) (fit : v.Fits B)
    (initial : BankConfig v.witnesses v.coins v.selectors → Circuit.State)
    (data : ∀ q i,i<B → initial q (verifierWire B v i)=bankInitial q i) :
    let run := fun q => universalVerifierAction B v (initial q)
    programAcceptance (spectatorProgram (D:=D) (E:=E) run)=programAcceptance v.action ⊗ₖ (1 : Matrix D D ℂ) ∧
    matrixPeak (programAcceptance (spectatorProgram (D:=D) (E:=E) run))=v.peak := by
  sorry

end HYM072
