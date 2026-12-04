import Formal.AntiferroWire
import Formal.Proof.Antiferromagnetic
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker

theorem antiferromagnetic_coordinates {n : ℕ} (p : PauliListing n) (d : ℕ) :
    splitMatrix n p.bonds.length ((antiferroListing p d).matrixWith negativeX) =
      isingPhysical ((positiveCore p).matrixWith negativeX) (fun i => (negativeWeight p i:ℝ)) d
        (fun i => (p.bonds.get i).2.first) (fun i => (p.bonds.get i).2.second) := by
  rw [ising_physical_couplings]
  let m := p.bonds.length
  let E : Config (n+m) ≃ Config n × Config m := (Fin.appendEquiv n m).symm
  let phi : QMatrix (n+m) ≃ₐ[ℂ] Matrix (Config n × Config m) (Config n × Config m) ℂ := reindexAlgEquiv ℂ ℂ E
  have spread {k : ℕ} (A : Fin k→QMatrix (n+m)) : splitMatrix n m (∑ i,A i)=∑ i,splitMatrix n m (A i) := map_sum phi _ _
  have add (A B : QMatrix (n+m)) : splitMatrix n m (A+B)=splitMatrix n m A+splitMatrix n m B := rfl
  have mult (r : ℝ) (A : QMatrix (n+m)) : splitMatrix n m (r • A)=r • splitMatrix n m A := rfl
  have neg (A : QMatrix (n+m)) : splitMatrix n m (-A)= -splitMatrix n m A := rfl
  have left (e : WitnessPair (Fin n)) : splitMatrix n m (localZZ (e.first.castAdd m) (e.second.castAdd m)) =
      localZZ e.first e.second ⊗ₖ (1 : QMatrix m) := by
    have eq := term_padding m (Term.zz e.first e.second e.distinct)
    change localZZ (e.first.castAdd m) (e.second.castAdd m)=_ at eq
    rw [eq]; ext ⟨x,a⟩ ⟨y,b⟩; simp [splitMatrix,padMatrix,Term.matrix]
  have cross (u : Fin n) (i : Fin m) := (split_ising_couplings u u i).1
  dsimp only [m] at spread add mult neg left cross
  simp only [PauliListing.matrixWith,PauliListing.diagonalPart,antiferroListing,positiveCore,isingEdges,
    List.map_append,List.map_map,List.sum_append,List.map_ofFn,List.sum_ofFn,list_sum_indices,Function.comp_apply,
    leftPair,crossPair,negativeX,add,spread,mult,neg,left,cross,(split_left_paulis _).1,(split_right_paulis _).1]
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,Matrix.sum_apply,kronecker_apply,
    Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Complex.real_smul,isingCoupling,isingField]
  push_cast
  simp only [add_mul,mul_add,neg_mul,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
  abel

theorem antiferromagnetic_listing_transfer {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b)
    (fields : ∀ z∈p.fields,0≤z.1) :
    let d := signedScale p.bonds.length (isingBudget p) (b-a)
    let y := antiferroListing p d
    let th := antiferroThresholds p a b d
    let E := matrixGround (p.matrixWith negativeX)
    let H := matrixGround (y.matrixWith negativeX)
    y.nonnegative ∧ |H-(E-(antiferroShift p d:ℝ))|≤((b-a:ℚ):ℝ)/4 ∧
    (E≤a → H≤th.1) ∧ ((b:ℝ)≤E → (th.2:ℝ)≤H) ∧ th.2-th.1=(b-a)/2 := by
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  have hx (u : Fin n) : (negativeX u).IsHermitian := by
    have hi : (flipPerm u)⁻¹=flipPerm u := rfl
    simp [negativeX,IsHermitian,pauliX,hi]
  have hy (u : Fin (n+p.bonds.length)) : (negativeX u).IsHermitian := by
    have hi : (flipPerm u)⁻¹=flipPerm u := rfl
    simp [negativeX,IsHermitian,pauliX,hi]
  have budget : 0 ≤ isingBudget p := by
    unfold isingBudget; rw [list_sum_indices,list_sum_indices]; positivity
  have result := signed_ising_thresholds ((positiveCore p).matrixWith negativeX)
    (pauli_listing_hermitian _ _ hx) (negativeWeight p) (fun _ => le_max_right _ _)
    (fun i => (p.bonds.get i).2.first) (fun i => (p.bonds.get i).2.second) (isingBudget p) a b budget ab (positive_core_rows p)
  dsimp only at result ⊢
  rw [signed_listing_decomposition _ fields,← antiferromagnetic_coordinates] at result
  have eq := reindex_ground (Fin.appendEquiv n p.bonds.length).symm _ (pauli_listing_hermitian (antiferroListing p d) _ hy)
  change matrixGround (splitMatrix n p.bonds.length _)=_ at eq
  change _ ∧ |matrixGround (splitMatrix n p.bonds.length _) - _|≤_ ∧ _ at result
  rw [eq] at result
  exact ⟨antiferromagnetic_nonnegative _ _ (Nat.le_max_left ..),result.2⟩
end HYM072
