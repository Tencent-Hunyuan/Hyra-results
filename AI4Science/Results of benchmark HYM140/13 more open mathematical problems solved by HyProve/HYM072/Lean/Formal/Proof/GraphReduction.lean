import Formal.GraphWire
import Formal.WireLength
import Formal.Expansion
import Formal.GraphLabels
import Formal.Proof.GraphSize
import Formal.Proof.GraphLabels
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem graph_reduction_promised {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i, 0 ≤ c i)
    (K : ℕ) (γ : ℚ) (hk : 1 ≤ K) (hg : 0<γ) (hK : (∑ i,c i)/γ ≤ K)
    (h : Interaction) (hh : h.IsHermitian) (w : Bits) (z : GraphWire)
    (read : graphField.decode w = some z) (legal : legalGraph z)
    (hpos : 0 < evalCoeffs c w.length) (gap : 1/evalCoeffs c w.length ≤ z.2.2.2.value-z.2.2.1.value) :
    let k := copyCount K r w.length
    let y := graphCopies z w.length k
    let raw := rawCopies (evalCoeffs c) (copyCount K r) γ w
    graphField.decode raw = some y ∧ legalGraph y ∧
    wireGraphEnergy h y = k*wireGraphEnergy h z ∧
    (wireGraphEnergy h z ≤ (z.2.2.1.value:ℝ) → wireGraphEnergy h y ≤ (y.2.2.1.value:ℝ)) ∧
    ((z.2.2.2.value:ℝ) ≤ wireGraphEnergy h z → (y.2.2.2.value:ℝ) ≤ wireGraphEnergy h y) ∧
    1/γ ≤ y.2.2.2.value-y.2.2.1.value ∧ raw.length ≤ 40*(k*w.length)^2 := by
  let k := copyCount K r w.length
  let y := graphCopies z w.length k
  have hp : 0<k := by dsimp [k,copyCount]; positivity
  have hb := (graph_check_correct z).mpr legal
  have pass : (graphCheck z && decide (1/evalCoeffs c w.length ≤ z.2.2.2.value-z.2.2.1.value)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hb,decide_eq_true gap⟩
  have eq : rawCopies (evalCoeffs c) (copyCount K r) γ w = graphField.write y := by
    simp only [rawCopies,read,pass,ite_true]; rfl
  have en := labelled_replication_energy z w.length k h hh legal
  have lo : y.2.2.1.value = k*z.2.2.1.value := by simp [y,graphCopies,affine_threshold_value]
  have hi : y.2.2.2.value = k*z.2.2.2.value := by simp [y,graphCopies,affine_threshold_value]
  dsimp only
  rw [eq]
  refine ⟨decode_written graph_codec _,(graph_copy_legality z legal _ _ hp).1,en,?_,?_,?_,
    encoded_replication_size _ _ k hp read legal⟩
  · intro h₁
    change wireGraphEnergy h y ≤ (y.2.2.1.value:ℝ)
    rw [lo,Rat.cast_mul,Rat.cast_natCast]
    exact en.le.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  · intro h₂
    change (y.2.2.2.value:ℝ) ≤ wireGraphEnergy h y
    rw [hi,Rat.cast_mul,Rat.cast_natCast]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans en.ge
  · change _ ≤ y.2.2.2.value-y.2.2.1.value
    rw [hi,lo,←mul_sub]
    exact replication_gap c hc _ _ hg _ _ hK hpos gap
end HYM072
