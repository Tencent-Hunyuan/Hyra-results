import Formal.RowResources

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem whole_row_budget (Q : Polynomial ℕ) (x : goodWire Q) :
    let z := x.val; let K := countK z; let k := outerExp z; let B := (rowBudget Q).eval (N z)
    N z≤B ∧ K≤B ∧ initialBoundary z K k≤B ∧ edgeCaps (wireRowList z K k) B := by
  sorry


theorem section_job_lists (z : OccWire) (K : ℕ) :
    let ps := jobPrefix true z.1 K z.2.2.1
    let ss := jobPrefix false z.1 K (oneLabels z.2.1)
    ps++ss=wireJobs z K ∧ seedPrefix z.1 z.2.2.1=wireSeeds z := by
  sorry

end HYM072.AssemblyInput
