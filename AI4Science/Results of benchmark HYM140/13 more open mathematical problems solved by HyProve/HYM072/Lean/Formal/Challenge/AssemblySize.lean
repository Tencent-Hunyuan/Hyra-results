import Formal.AssemblySize

namespace HYM072
open Polynomial
variable {n m M : ℕ}

theorem nat_poly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  sorry


theorem chain_shift_height (K M : ℕ) :
    ratHeight (M*chainChi (chainScale K))≤chainShiftFormula.bound (K+M+1) := by
  sorry


theorem assembly_resource_bound (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let B := portSizeArgument K ε
    let count := assemblyUses K m M
    let G := assembleOccurrences K ε w u v
    Fintype.card G.network.Vertex≤n+2*M+count*portResourcePolys.1.eval B ∧
    G.network.graph.edges.card≤3*M+count*portResourcePolys.2.1.eval B ∧
    (fractionOf (assemblyOffset K ε w u v)).bits.length ≤
      4*((portResourcePolys.2.2.eval B+1+chainShiftFormula.bound (K+M+1))*(count+1)+1)+3 := by
  sorry

end HYM072
