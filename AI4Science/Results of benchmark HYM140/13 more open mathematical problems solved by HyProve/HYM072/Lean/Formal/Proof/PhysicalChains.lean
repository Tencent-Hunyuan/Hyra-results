import Formal.PhysicalChains
import Formal.Proof.FormalEnergy
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {n M : ℕ}

theorem chain_pair_injective (u v : Fin M → Fin n) : Function.Injective (chainPair u v) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  fin_cases a <;> fin_cases b <;> simp_all [chainPair]

theorem chain_graph_edges (u v : Fin M → Fin n) : (chainGraph u v).edges.card=3*M := by
  simp [chainGraph,Finset.card_image_of_injective _ (chain_pair_injective u v),Nat.mul_comm]

private theorem slot_zero (A : Matrix (Fin 4) (Fin 4) ℂ) {m : ℕ} :
    chainSlot (0 : Fin (m+1)) A =
      (A ⊗ₖ (1 : Matrix (ChainConfig m) (ChainConfig m) ℂ)).submatrix splitChain splitChain := by
  ext x y
  have test : (∀ k, k≠0 → x k=y k) ↔ (fun j : Fin m => x j.succ)=(fun j : Fin m => y j.succ) := by
    simp [Fin.forall_fin_succ,funext_iff]
  simp only [chainSlot,submatrix_apply,kroneckerMap_apply,one_apply]
  change (if ∀ k, k≠0 → x k=y k then _ else 0) = A (x 0) (y 0)*(if (fun j : Fin m => x j.succ)=(fun j : Fin m => y j.succ) then 1 else 0)
  split_ifs <;> simp_all

private theorem slot_succ {m : ℕ} (j : Fin m) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    chainSlot j.succ A =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ chainSlot j A).submatrix splitChain splitChain := by
  ext x y
  have test : (∀ k, k≠j.succ → x k=y k) ↔ x 0=y 0 ∧ (∀ k, k≠j → x k.succ=y k.succ) := by
    simp [Fin.forall_fin_succ,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j)]
  simp only [chainSlot,submatrix_apply,kroneckerMap_apply,one_apply]
  change (if ∀ k, k≠j.succ → x k=y k then _ else _) = (if x 0=y 0 then 1 else 0)*
    (if ∀ k, k≠j → x k.succ=y k.succ then _ else _)
  split_ifs <;> first | rfl | (simp_all only [one_mul,zero_mul] <;> tauto)

theorem fibre_sum_slots {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ) :
    fibreSum A=∑ j, chainSlot j (A j) := by
  induction m with
  | zero => simp [fibreSum]
  | succ m ih =>
    rw [Fin.sum_univ_succ,slot_zero,fibreSum,ih]
    simp_rw [slot_succ]
    ext x y
    simp [tensorSum,submatrix_apply,Matrix.add_apply,Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
end HYM072
