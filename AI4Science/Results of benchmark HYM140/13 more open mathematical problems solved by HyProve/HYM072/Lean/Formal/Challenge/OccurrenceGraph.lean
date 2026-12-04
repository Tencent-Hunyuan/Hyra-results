import Formal.OccurrenceGraph

namespace HYM072
open Matrix
open scoped Kronecker
variable {n m M : ℕ}

theorem requests_length (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (assemblyRequests K w u v).length=(2*K+2)*M+m := by
  sorry


theorem requests_in_range (K : ℕ) (hK : 20≤K) (w : Fin m → Fin n) (u v : Fin M → Fin n)
    (p : FieldRequest (ChainSites n M)) (h : p∈assemblyRequests K w u v) :
    0≤p.theta ∧ p.theta≤1 ∧ |p.rho|≤100 := by
  sorry


theorem generated_fields_realize (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let τ := ε/(K+1)
    ∀ p∈(assemblyRequests K w u v).map (fieldUse τ), p.port.Realizes (portTarget p.theta p.rho) τ := by
  sorry

end HYM072
