import Formal.SelectorIndex
import Formal.Proof.Selector
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem selected_edge_number {M s i : ℕ} (hi : 1 ≤ i) (hm : i ≤ M) :
    selectedEdge M s = some ⟨i-1,by omega⟩ ↔ s = i-1 := by
  unfold selectedEdge; split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem selected_idle (M s : ℕ) : selectedEdge M s = none ↔ M ≤ s := by
  unfold selectedEdge; split_ifs <;> simp_all <;> omega

theorem singleton_selector : selectedEdge 1 0 = some 0 ∧ selectedEdge 1 1 = none := by decide

theorem selected_matrix_average {M : ℕ} (idle : ℕ) (Γ t : ℝ) (H : Fin M → Matrix ι ι ℂ) :
    ((M+idle:ℝ)⁻¹) • (∑ s : Fin (M+idle), selectedAcceptance Γ t H s) =
      selectorAverage idle Γ t H := by
  rw [Fin.sum_univ_add]
  simp [selectedAcceptance,selectedEdge,selectorAverage,smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_eq_inv_mul,mul_assoc]
end HYM072
