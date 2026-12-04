import Formal.AssemblyTheorem

namespace HYM072
open Matrix
variable {n m M : ℕ}
theorem requested_chain_fields (K : ℕ) (u v : Fin M → Fin n) (j : Fin M) :
    let L : ℝ := chainScale K
    ((chainRequests K u v j).map requestMatrix).sum =
      (-L) • atSite (.inr (j,false)) ancillaZ+(-L) • atSite (.inr (j,true)) ancillaZ+
        (-etaU L) • atSite (.inl (u j)) ancillaZ+(-etaV L) • atSite (.inl (v j)) ancillaZ := by
  sorry


theorem requested_assembly_fields (K : ℕ) (τ : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    requestedFields ((assemblyRequests K w u v).map (fieldUse τ)) =
      formalChainFields (chainScale K) u v+formalWorkFields M (chainScale K) w := by
  sorry


theorem assembled_edge_energy (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let L : ℝ := chainScale K
    let G := assembleOccurrences K ε w u v
    |matrixGround (graphOp fixedInteraction G.network.graph)-
      ((G.offset:ℝ)+matrixGround (assemblyHamiltonian L w u v))| ≤ (m+2*(M:ℝ))*ε := by
  sorry


theorem lemma_three_six_energy (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) (hm : (m:ℝ)≤(chainScale K:ℝ)) :
    let L : ℝ := chainScale K
    let a := alpha L
    let G := assembleOccurrences K ε w u v
    |matrixGround (graphOp fixedInteraction G.network.graph)-((assemblyOffset K ε w u v:ℝ)+
       a*matrixGround (workTerms w+pairTerms u v))| ≤
      80000*M/L^4+1152*a*m*M/L^2+4608*a^2*m^2*M^2/L^3+(m+2*(M:ℝ))*ε := by
  sorry

end HYM072
