import Formal.ChainFields

namespace HYM072
open Matrix
open scoped Kronecker
variable {n m M : ℕ}

theorem chain_fibre_fields (L : ℝ) (s t : Bool) :
    fibreMatrix L (!s) (!t)=physicalEdgeFibre s t+diagonal (fun i => (chainFieldValue L s t i:ℂ)) := by
  sorry


theorem physical_pinned_chains (L : ℝ) (u v : Fin M → Fin n) :
    (graphOp fixedInteraction (chainGraph u v)+formalChainFields L u v).submatrix
        (packedChains n M) (packedChains n M)=chainHamiltonian L u v := by
  sorry


theorem physical_assembly_coordinates (L : ℝ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (graphOp fixedInteraction (chainGraph u v)+formalChainFields L u v+formalWorkFields M L w).submatrix
      (packedChains n M) (packedChains n M)=assemblyHamiltonian L w u v := by
  sorry

end HYM072
