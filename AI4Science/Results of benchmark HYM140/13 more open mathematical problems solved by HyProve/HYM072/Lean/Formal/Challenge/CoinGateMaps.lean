import Formal.CoinTableMaps

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format} {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}

theorem moved_wire_expr (access : TableAccess A R T) (k : Fin 4×Fin 4)
    {j : A.Val→ℕ} (J : Maps A natural j) :
    Generated A (fun x => ((T x).movedBit k (j x)).relabel Fin.val) := by
  sorry


theorem partner_wire_expr (access : TableAccess A R T) {j : A.Val→ℕ} (J : Maps A natural j) :
    Generated A (fun x => ((T x).partnerBit (j x)).relabel Fin.val) := by
  sorry


theorem gate_control_expr (access : TableAccess A R T) :
    Generated A (fun x => (T x).gateControl.relabel Fin.val) := by
  sorry


theorem coin_gate_bit_map (access : TableAccess A R T) (j : (x : A.Val)→Fin (R x+3))
    (J : Maps A natural (fun x => (j x).val)) :
    Generated A (fun x => ((T x).gateBit (j x)).relabel Fin.val) := by
  sorry

end HYM072.PortableFormula
