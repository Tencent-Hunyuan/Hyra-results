import Formal.NormalizationMachine

namespace HYM072
open Encoding Polynomial ParserStage Turing

theorem graph_guard_agrees (P : Polynomial ℚ) (pos : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (w : Bits) :
    graphAdmitted P w=(graphField.decode w).any (fun z => graphCheck z && decide (1/P.eval (w.length:ℚ)≤z.2.2.2.value-z.2.2.1.value)) := by
  sorry


theorem raw_graph_copy_algorithm {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i,0≤c i)
    (hp : ∀ n,0<n → 0<evalCoeffs c n) (K : ℕ) (hk : 0<K) (γ : ℚ) :
    Nonempty (TM2ComputableInPolyTime id id (rawCopies (evalCoeffs c) (copyCount K r) γ)) := by
  sorry


theorem graph_normalization_many_one {r d : ℕ} (c : Fin (r+1) → ℚ) (v : Fin (d+1) → ℚ)
    (hc : ∀ i,0≤c i) (hv : ∀ i,0≤v i) (cs : 0<c (Fin.last r)) (vs : 0<v (Fin.last d))
    (K : ℕ) (hK : (∑ i,c i)/v (Fin.last d)≤K) (h : Interaction) (herm : h.IsHermitian) :
    let γ := v (Fin.last d)
    let g := rawCopies (evalCoeffs c) (copyCount K r) γ
    Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,∃ y : GraphWire,
      graphField.decode (g w)=some y ∧ legalGraph y ∧ 1/γ≤y.2.2.2.value-y.2.2.1.value ∧
      1/evalCoeffs v (g w).length≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z,graphField.decode w=some z → legalGraph z → 1/evalCoeffs c w.length≤z.2.2.2.value-z.2.2.1.value →
        y=graphCopies z w.length (copyCount K r w.length) ∧
        wireGraphEnergy h y=copyCount K r w.length*wireGraphEnergy h z ∧
        (wireGraphEnergy h z≤(z.2.2.1.value:ℝ) → wireGraphEnergy h y≤(y.2.2.1.value:ℝ)) ∧
        ((z.2.2.2.value:ℝ)≤wireGraphEnergy h z → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y) := by
  sorry

end HYM072
