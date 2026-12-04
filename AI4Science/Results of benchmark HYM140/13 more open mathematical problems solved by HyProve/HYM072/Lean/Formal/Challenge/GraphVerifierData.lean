import Formal.GraphVerifierData

namespace HYM072
open Matrix

theorem local_real_hermitian (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ i j,H i j=H j i) :
    (interactionOf H).IsHermitian := by
  sorry


theorem rounded_simulator_energy {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symm : ∀ a b,H a b=H b a) (off : ∀ a b,a≠b → H a b≤0)
    (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (u : ℕ) (G : OrderedGraph V) :
    let z := roundedEntries approx u
    |matrixGround (graphOp (interactionOf (fun a b => z a b)) G)-matrixGround (graphOp (interactionOf H) G)|≤
      4*G.edges.card*(1/(2:ℝ)^u) := by
  sorry


theorem measured_graph_bound {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symm : ∀ a b,H a b=H b a) (K : ℕ) (bound : ∀ b, ∑ a,|H a b|≤K) (G : OrderedGraph V) :
    |matrixGround (graphOp (interactionOf H) G)|≤G.edges.card*K := by
  sorry


theorem verified_selected_table (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (N M K : ℕ) (hk : 0<K) (hm : 0<M) (mn : M≤N) (bound : ∀ b, ∑ a,|H a b|≤K)
    (a b : ℚ) (ab : a<b) (lo : -(2*(N:ℚ)*K)≤a) (hi : b≤2*N*K) :
    let r := gammaExponent N K
    let u := entryPrecision N M K (b-a)
    let v := midpointPrecision (b-a)
    let T := nearestNumerator v ((a+b)/2)
    let B := selectLocal M r u v T (approximateNumerator approx u)
    ∃ c, tableForEdge approx N M K a b=some c ∧
      (∀ i j, (c.count i j:ℚ)/2^(coinPrecision r u v)=B i j) ∧
      |valueDyadic v T-(a+b)/2|<(b-a)/256 ∧ 4*M*(1/(2:ℚ)^u)≤(b-a)/32 := by
  sorry

end HYM072
