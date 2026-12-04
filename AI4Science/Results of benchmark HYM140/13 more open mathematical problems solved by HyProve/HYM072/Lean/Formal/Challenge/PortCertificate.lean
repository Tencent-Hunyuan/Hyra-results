import Formal.PortCertificate

namespace HYM072
open Polynomial

theorem formula_polynomial_eval (q : OffsetFormula) (p : Polynomial ℕ) (b : ℕ) :
    (q.poly p).eval b=q.bound (p.eval b) := by
  sorry


theorem port_resource_evaluations (b : ℕ) :
    portResourcePolys.1.eval b=portVertexBudget b ∧ portResourcePolys.2.1.eval b=portEdgeBudget b ∧
    portResourcePolys.2.2.eval b=2*portOffsetFormula.bound (offsetInputBudget b)+7 := by
  sorry


theorem port_energy_and_encoding (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) (he : 0<ε) :
    ∃ (b : ℕ) (G : FixedPort), (b:ℚ)≤max 2 (400/ε) ∧ makePort θ ρ ε=some G ∧
      G.fresh≤portResourcePolys.1.eval b ∧ G.graph.edges.card≤portResourcePolys.2.1.eval b ∧
      (fractionOf G.offset).bits.length≤portResourcePolys.2.2.eval b ∧ G.Realizes (portTarget θ ρ) ε := by
  sorry

end HYM072
