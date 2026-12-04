import Formal.AssemblyTotals

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem assembled_affine_words (z : OccWire) (b : Bank) (basics : ∀ i : Basic,b (key i)=collected z (key i))
    (scale : value (b (workKey .k))=countK z) (tiles : ∀ t,tileValues (tileView b t) t (countK z) (outerExp z)) :
    let v := vbank b; let K := countK z; let k := outerExp z; let α := chainAlpha (chainScale K)
    (0<shiftRatio.den.eval v ∧ shiftRatio.eval v=correction K k z.2.1.length z.2.2.1.length) ∧
    (0<alphaRatio.den.eval v ∧ alphaRatio.eval v=α) ∧ (0<errorRatio.den.eval v ∧ errorRatio.eval v=α*sourceGap z/16) := by
  sorry


theorem assembled_scalar (K : ℕ) (ep : ℚ) (hK : 20≤K) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    assemblyOffset K ep w u v=correction K (tolerancePower (200/(ep/(K+1)))) m M := by
  sorry

end HYM072.AssemblyInput
