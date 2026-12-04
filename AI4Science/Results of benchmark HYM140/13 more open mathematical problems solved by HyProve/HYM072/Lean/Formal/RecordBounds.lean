import Formal.RecordIteration
namespace HYM072.AssemblyInput
open Polynomial Encoding
def widths (b : Bank) (B : ℕ) := ∀ i,(start b i).length≤B
noncomputable def streamBound : Polynomial ℕ := X*(4*(X+1)+6)+X+1
noncomputable def recordBound : Polynomial ℕ := streamBound+3*X*(4*(3*X+2)+6)+4*X+5
end HYM072.AssemblyInput
