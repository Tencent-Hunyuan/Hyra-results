import Formal.SelectorProgram

namespace HYM072
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

theorem pair_acceptance_matrix {R : ℕ} (e : WitnessPair V) (T : CoinTable (2^R)) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (entries : ∀ a b, (T.count a b:ℚ)/2^R=B a b) :
    programAcceptance (onPair e.first e.second e.distinct T.physicalGate)=
      (1/2:ℝ) • ((1 : Matrix (Spin V) (Spin V) ℂ)+edgeOp (rationalInteraction B) (e.first,e.second)) := by
  sorry


theorem selector_local_edge (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (e : WitnessPair V) :
    let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
    edgeOp (rationalInteraction (selectLocal M r u v t H)) (e.first,e.second)=
      (1/2+(valueDyadic v t:ℝ)/(2:ℝ)^r) • (1 : Matrix (Spin V) (Spin V) ℂ) -
      ((M:ℝ)/(2:ℝ)^r) • edgeOp K (e.first,e.second) := by
  sorry


theorem selector_idle_edge (e : WitnessPair V) :
    edgeOp (rationalInteraction idleLocal) (e.first,e.second)=(1/2:ℝ) • (1 : Matrix (Spin V) (Spin V) ℂ) := by
  sorry

end HYM072
