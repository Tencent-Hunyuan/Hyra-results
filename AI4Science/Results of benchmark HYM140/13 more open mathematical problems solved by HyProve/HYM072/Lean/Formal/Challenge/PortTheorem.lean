import Formal.PlacedPort
import Formal.PortResources

namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_nominal_energy (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    let e := 2^(k+7)
    let L := portLists s e
    let M : ℝ := e*s.den^2
    let x : ℝ := s.xNum/s.den
    let z : ℝ := s.zNum/s.den
    let shift := -M*(1+x^2)-M*(1+z^2)+axialOffset z+transverseOffset x
    let target := shift+matrixGround (Y+s.effective ⊗ₖ (1 : Matrix E E ℂ))
    0 ≤ target-matrixGround (portNominalSystem L Y) ∧
      target-matrixGround (portNominalSystem L Y) ≤ 2/(2:ℝ)^k := by
  sorry


theorem assemble_port_uniform (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9)) :
    (assemblePort s k).Realizes s.effective (3/(2:ℝ)^k) := by
  sorry


theorem lemma_three_four_energy (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) (he : 0<ε) :
    ∃ G : FixedPort, makePort θ ρ ε=some G ∧ G.Realizes (portTarget θ ρ) ε := by
  sorry


theorem lemma_three_four_graph (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) (he : 0<ε) :
    ∃ (b : ℕ) (G : FixedPort), (b:ℚ)≤max 2 (400/ε) ∧ makePort θ ρ ε=some G ∧
      G.fresh≤portVertexBudget b ∧ G.graph.edges.card≤portEdgeBudget b ∧ G.Realizes (portTarget θ ρ) ε := by
  sorry

end HYM072
