import Formal.PortCertificate
import Formal.Proof.PortTheorem
import Formal.Proof.RatHeight
import Mathlib.Tactic
namespace HYM072
open Polynomial

theorem formula_polynomial_eval (q : OffsetFormula) (p : Polynomial ℕ) (b : ℕ) :
    (q.poly p).eval b=q.bound (p.eval b) := by
  induction q <;> simp_all [OffsetFormula.poly,OffsetFormula.bound]

theorem port_resource_evaluations (b : ℕ) :
    portResourcePolys.1.eval b=portVertexBudget b ∧ portResourcePolys.2.1.eval b=portEdgeBudget b ∧
    portResourcePolys.2.2.eval b=2*portOffsetFormula.bound (offsetInputBudget b)+7 := by
  simp [portResourcePolys,portVertexBudget,portEdgeBudget,offsetInputBudget,portScaleBudget,portListBudget,
    formula_polynomial_eval]

set_option maxHeartbeats 1600000 in
theorem port_energy_and_encoding (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) (he : 0<ε) :
    ∃ (b : ℕ) (G : FixedPort), (b:ℚ)≤max 2 (400/ε) ∧ makePort θ ρ ε=some G ∧
      G.fresh≤portResourcePolys.1.eval b ∧ G.graph.edges.card≤portResourcePolys.2.1.eval b ∧
      (fractionOf G.offset).bits.length≤portResourcePolys.2.2.eval b ∧ G.Realizes (portTarget θ ρ) ε := by
  let k := tolerancePower (200/ε)
  obtain ⟨s,read,den,_,hx,_,hz,hp,hm,_⟩ := calibrated_port_parameters θ ρ (k+9) h₀ h₁ hρ
  have made : makePort θ ρ ε=some (assemblePort s k) := congrArg (Option.map (fun v => assemblePort v k)) read
  obtain ⟨G,gr,energy⟩ := lemma_three_four_energy θ ρ ε h₀ h₁ hρ he
  have eq : assemblePort s k = G := Option.some.inj (made.symm.trans gr)
  have counts := calibrated_port_graph_size s k den (den ▸ hx) (den ▸ hz) hp hm
  have bits := assembled_offset_bits s k den (den ▸ hx) (den ▸ hz) hp hm
  have polys := port_resource_evaluations (2^k)
  refine ⟨2^k,_,?_,made,counts.1.trans_eq polys.1.symm,counts.2.trans_eq polys.2.1.symm,
    bits.trans_eq polys.2.2.symm,eq ▸ energy⟩
  have num : (2:ℚ)*(200/ε)=400/ε := by ring
  simpa only [Nat.cast_pow,Nat.cast_ofNat,num,k] using (tolerance_power_bounds (200/ε)).2
end HYM072
