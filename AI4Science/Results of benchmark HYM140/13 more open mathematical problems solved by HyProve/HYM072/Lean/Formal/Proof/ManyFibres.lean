import Formal.ManyFibres
import Formal.Proof.TensorGap
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker

theorem chain_vector_split {m : ℕ} (v : Fin (m+1) → Fin 4 → ℂ) (x : ChainConfig (m+1)) :
    chainVector v x = vectorTensor (v 0) (chainVector (fun j => v j.succ)) (splitChain x) := by
  rw [chainVector,Fin.prod_univ_succ]; rfl

theorem chain_vector_unit {m : ℕ} (v : Fin m → Fin 4 → ℂ) (hv : ∀ j, star (v j) ⬝ᵥ v j=1) :
    star (chainVector v) ⬝ᵥ chainVector v=1 := by
  have eq : star (chainVector v) ⬝ᵥ chainVector v = ∏ j, (star (v j) ⬝ᵥ v j) := by
    simp only [chainVector,dotProduct,Pi.star_apply,star_prod,← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun j x => star (v j x)*v j x)).symm
  simp [eq,hv]

theorem many_fibre_order {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin m → Fin 4 → ℂ)
    (a : Fin m → ℝ) (L : ℝ) (hL : 0≤L) (hv : ∀ j, star (v j) ⬝ᵥ v j=1)
    (floor : ∀ j, (A j-a j • 1-L • (1-vectorProjector (v j))).PosSemidef) :
    (fibreSum A-(∑ j, a j) • 1-L • (1-vectorProjector (chainVector v))).PosSemidef := by
  induction m with
  | zero =>
    have q : vectorProjector (chainVector v)=1 := by
      ext i j
      simp [vectorProjector,vecMulVec,chainVector,one_apply,Subsingleton.elim i j]
    simpa [fibreSum,q] using (PosSemidef.zero (n:=ChainConfig 0) (R:=ℂ))
  | succ m ih =>
    let A' := fun j : Fin m => A j.succ
    let v' := fun j : Fin m => v j.succ
    let a' := fun j : Fin m => a j.succ
    have tailFloor := ih A' v' a' (fun j => hv j.succ) (fun j => floor j.succ)
    have bound := tensor_penalty_order (A 0) (fibreSum A') (v 0) (chainVector v') (a 0) (∑ j, a' j) L hL
      (hv 0) (chain_vector_unit v' (fun j => hv j.succ)) (floor 0) tailFloor
    convert bound.submatrix splitChain using 1
    ext i j
    have test : splitChain i=splitChain j ↔ i=j := splitChain.injective.eq_iff
    simp only [fibreSum,Fin.sum_univ_succ,submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,one_apply,test,
      vectorProjector,vecMulVec,Matrix.of_apply,Pi.star_apply,chain_vector_split v i,chain_vector_split v j,A',a',v']
theorem physical_many_fibre_order {m : ℕ} (L : ℝ) (hL : 100≤L) (p r : Fin m → Bool)
    (v : Fin m → Mediator) (hn : ∀ j, ‖v j‖=1) (hp : ∀ j, 0<v j 0)
    (hv : ∀ j, rawFibre L (bitValue (p j)) (bitValue (r j)) *ᵥ WithLp.ofLp (v j) =
      realMinimum (rawFibre L (bitValue (p j)) (bitValue (r j))) • WithLp.ofLp (v j)) :
    let A := fun j => fibreMatrix L (p j) (r j)
    (fibreSum A-(∑ j, matrixGround (A j)) • 1-
      L • (1-vectorProjector (chainVector (fun j => WithLp.ofLp (complexVector (v j)))))).PosSemidef := by
  apply many_fibre_order _ _ _ L (by linarith)
  · intro j
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,complex_vector_norm,hn]
    norm_num
  · intro j
    exact physical_fibre_order L hL _ _ _ (hn j) (hp j) (hv j)
theorem fibre_sum_hermitian {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (ha : ∀ j, (A j).IsHermitian) : (fibreSum A).IsHermitian := by
  induction m with
  | zero => exact isHermitian_zero
  | succ m ih =>
    have hh := ih (fun j => A j.succ) (fun j => ha j.succ)
    apply IsHermitian.submatrix
    simp [IsHermitian,tensorSum,conjTranspose_kronecker,(ha 0).eq,hh.eq]

theorem fibre_sum_ground {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (ha : ∀ j, (A j).IsHermitian) : matrixGround (fibreSum A)=∑ j, matrixGround (A j) := by
  induction m with
  | zero =>
    simp [fibreSum,matrixGround,ground]
  | succ m ih =>
    let T := tensorSum (A 0) (fibreSum (fun j => A j.succ))
    have ht := fibre_sum_hermitian (fun j => A j.succ) (fun j => ha j.succ)
    have hT : T.IsHermitian := by simp [IsHermitian,T,tensorSum,conjTranspose_kronecker,(ha 0).eq,ht.eq]
    calc
      matrixGround (fibreSum A) = matrixGround T := reindex_ground splitChain.symm T hT
      _ = _ := by rw [Fin.sum_univ_succ,tensorSum_ground _ _ (ha 0) ht,ih _ (fun j => ha j.succ)]

private theorem tensor_action {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (v : I → ℂ) (w : J → ℂ) (a b : ℂ)
    (ha : A *ᵥ v=a • v) (hb : B *ᵥ w=b • w) :
    tensorSum A B *ᵥ vectorTensor v w=(a+b) • vectorTensor v w := by
  have kron (C : Matrix I I ℂ) (D : Matrix J J ℂ) :
      (C ⊗ₖ D) *ᵥ vectorTensor v w=vectorTensor (C *ᵥ v) (D *ᵥ w) := by
    funext ⟨i,j⟩
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,vectorTensor,kronecker_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:= (Finset.univ : Finset J))]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [tensorSum,add_mulVec,kron,kron,one_mulVec,one_mulVec,ha,hb]
  funext ⟨i,j⟩
  simp [vectorTensor]; ring

theorem chain_vector_eigen {m : ℕ} (A : Fin m → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin m → Fin 4 → ℂ)
    (a : Fin m → ℂ) (ha : ∀ j, A j *ᵥ v j=a j • v j) :
    fibreSum A *ᵥ chainVector v=(∑ j, a j) • chainVector v := by
  induction m with
  | zero => simp [fibreSum]
  | succ m ih =>
    let w := chainVector (fun j => v j.succ)
    let p := vectorTensor (v 0) w
    have align : chainVector v=p ∘ splitChain := funext (chain_vector_split v)
    have h := tensor_action (A 0) _ (v 0) w _ _ (ha 0)
      (ih (fun j => A j.succ) (fun j => v j.succ) (fun j => a j.succ) (fun j => ha j.succ))
    rw [fibreSum,submatrix_mulVec_equiv,align,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
      h,Fin.sum_univ_succ]
    rfl
end HYM072
