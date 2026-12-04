import Formal.GraphDecision

namespace HYM072
open Matrix

theorem listed_graph_matrix (G : OrderedGraph (Fin n)) (K : Interaction) :
    (∑ i,edgeOp K ((witnessEdges G i).first,(witnessEdges G i).second))=graphOp K G := by
  sorry


theorem graph_verifier_promised (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (G : OrderedGraph (Fin n)) (N K : ℕ) (hk : 0<K) (hm : 0<G.edges.card) (mn : G.edges.card≤N)
    (bound : ∀ b, ∑ a,|H a b|≤K) (a b q : ℚ) (hq : 1≤q) (gap : 1/q≤b-a)
    (lo : -(2*(N:ℚ)*K)≤a) (hi : b≤2*N*K) :
    let M := G.edges.card
    let r := gammaExponent N K
    let u := entryPrecision N M K (b-a)
    let v := midpointPrecision (b-a)
    let R := coinPrecision r u v
    let d := 2^selectorWidth M-M
    let source := matrixGround (graphOp (interactionOf H) G)
    ∃ C I : CoinTable (2^R), tableForEdge approx N M K a b=some C ∧ checkedCoins idleLocal R=some I ∧
      let bank := pairBank (S:=M+d) (witnessEdges G) (witnessEdges G ⟨0,hm⟩) C I
      let prob := matrixPeak (programAcceptance (multiplex bank))
      (source≤a → (completeness q (2^r):ℝ)<prob) ∧ (b≤source → prob≤3/4) := by
  sorry

end HYM072
