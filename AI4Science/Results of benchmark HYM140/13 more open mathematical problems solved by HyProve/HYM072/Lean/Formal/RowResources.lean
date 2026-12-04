import Formal.AssemblyTotals
namespace HYM072.AssemblyInput
open Encoding OccurrenceTiles Polynomial
def goodWire (Q : Polynomial ℕ) := {z : OccWire // legalOcc z ∧ 0<sourceGap z ∧ 1/sourceGap z≤(↑(Q.eval (N z)):ℚ)}
def validGap {Q : Polynomial ℕ} (u : goodWire Q) : admissible Q := ⟨u.val,u.property.2⟩
noncomputable def rowBudget (Q : Polynomial ℕ) := Polynomial.X+chainCountPoly Q+assembledVertexPoly Q+assembledEdgePoly Q
end HYM072.AssemblyInput
