import Formal.PhysicalChains

namespace HYM072
open Matrix
open scoped Kronecker
variable {n M : ℕ}

theorem chain_pair_injective (u v : Fin M → Fin n) : Function.Injective (chainPair u v) := by
  sorry


theorem chain_graph_edges (u v : Fin M → Fin n) : (chainGraph u v).edges.card=3*M := by
  sorry


theorem fibre_sum_slots {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ) :
    fibreSum A=∑ j, chainSlot j (A j) := by
  sorry

end HYM072
