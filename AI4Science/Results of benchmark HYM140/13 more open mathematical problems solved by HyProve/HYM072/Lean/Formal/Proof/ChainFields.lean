import Formal.ChainFields
import Formal.Proof.ChainPlacement
import Formal.Proof.WeightedPinSystem
import Formal.Proof.Spectator
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {n m M : ℕ}

theorem chain_fibre_fields (L : ℝ) (s t : Bool) :
    fibreMatrix L (!s) (!t)=physicalEdgeFibre s t+diagonal (fun i => (chainFieldValue L s t i:ℂ)) := by
  ext i j
  have f := congrArg Complex.ofReal (physical_chain_fibres L (!s) (!t) i j)
  by_cases e : i=j
  · subst j
    cases s <;> cases t <;> fin_cases i <;>
      simp [fibreMatrix,physicalEdgeFibre,chainFieldValue,diagonal_apply,one_apply,Complex.real_smul,
        bitValue,spinSign,cBit,dBit] at f ⊢ <;> linear_combination f
  · simpa [fibreMatrix,physicalEdgeFibre,diagonal_apply,one_apply,e,Complex.real_smul] using f

private theorem slot_add_diag (j : Fin M) (A : Matrix (Fin 4) (Fin 4) ℂ) (f : Fin 4 → ℂ) :
    chainSlot j (A+diagonal f)=chainSlot j A+diagonal (fun x => f (x j)) := by
  ext x y
  have eq : (∀ k, k≠j → x k=y k) ∧ x j=y j ↔ x=y := by
    constructor
    · rintro ⟨h,a⟩; funext k; by_cases e : k=j
      · simpa [e] using a
      · exact h k e
    · rintro rfl; simp
  simp only [chainSlot,diagonal_apply,Matrix.add_apply]
  split_ifs <;> first | (solve | simp_all only [add_zero]) | (exfalso; tauto)

theorem physical_pinned_chains (L : ℝ) (u v : Fin M → Fin n) :
    (graphOp fixedInteraction (chainGraph u v)+formalChainFields L u v).submatrix
        (packedChains n M) (packedChains n M)=chainHamiltonian L u v := by
  simp only [Matrix.submatrix_add,Pi.add_apply,physical_graph_coordinates]
  ext ⟨s,x⟩ ⟨t,y⟩
  have z (w : ChainSites n M) : atSite w ancillaZ=diagonal (fun σ => (spinSign (σ w):ℂ)) :=
    atSite_diagonal w _
  simp only [chainHamiltonian,workFibres,formalChainFields,submatrix_apply,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,z,diagonal_apply,fibre_sum_slots,physicalFamily,chain_fibre_fields,slot_add_diag]
  by_cases eq : s=t
  · subst t
    simp only [ite_true,Matrix.sum_apply,Matrix.add_apply,diagonal_apply,Finset.sum_add_distrib,add_right_inj]
    have test : packedChains n M (s,x)=packedChains n M (s,y) ↔ x=y := by simp
    by_cases a : x=y
    · subst y
      simp only [ite_true]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      simp [packedChains,chainDigit,chainFieldValue,Complex.real_smul]
      ring
    · simp [test,a]
  · have ne : packedChains n M (s,x)≠packedChains n M (t,y) := by simpa [eq]
    simp [eq,ne]

private theorem central_site_coordinates (c : Fin n) (A : Matrix Bool Bool ℂ) :
    (atSite (Sum.inl c : ChainSites n M) A).submatrix (packedChains n M) (packedChains n M) =
      atSite c A ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ) := by
  ext ⟨s,x⟩ ⟨t,y⟩
  have test : (∀ i : ChainSites n M, i≠.inl c → packedChains n M (s,x) i=packedChains n M (t,y) i) ↔
      (∀ i, i≠c → s i=t i) ∧ x=y := by
    constructor
    · intro h; refine ⟨fun i ne => h (.inl i) (by simp [ne]),?_⟩
      funext j; apply chainDigit.injective; funext b; exact h (.inr (j,b)) (by simp)
    · rintro ⟨h,rfl⟩ (i|p) ne
      · exact h i (fun e => ne (congrArg Sum.inl e))
      · rfl
  simp only [submatrix_apply,atSite,kronecker_apply,one_apply]
  split_ifs <;> try simp only [mul_zero,mul_one,zero_mul] <;> first | rfl | (exfalso; tauto)

theorem physical_assembly_coordinates (L : ℝ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (graphOp fixedInteraction (chainGraph u v)+formalChainFields L u v+formalWorkFields M L w).submatrix
      (packedChains n M) (packedChains n M)=assemblyHamiltonian L w u v := by
  rw [Matrix.submatrix_add]
  simp only [Pi.add_apply]
  rw [physical_pinned_chains,assemblyHamiltonian]
  congr 1
  ext x y
  change (∑ j, alpha L • atSite (.inl (w j) : ChainSites n M) ancillaA) (packedChains n M x) (packedChains n M y)=_
  have entry (j : Fin m) := congrFun (congrFun (central_site_coordinates (M:=M) (w j) ancillaA) x) y
  simp only [submatrix_apply,(ancilla_site_paulis _).1,kroneckerMap_apply] at entry
  simp [Matrix.sum_apply,Matrix.smul_apply,workTerms,kroneckerMap_apply,entry,Finset.sum_mul,
    Finset.smul_sum,Complex.real_smul,Finset.mul_sum,mul_assoc]
end HYM072
