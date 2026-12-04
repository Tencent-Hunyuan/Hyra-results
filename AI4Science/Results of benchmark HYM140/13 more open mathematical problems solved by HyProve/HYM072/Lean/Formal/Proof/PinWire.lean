import Formal.PinWire
import Formal.Proof.WeightedListing
import Formal.Proof.RegisterPaulis
import Formal.Proof.TransverseSystem
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker

theorem list_sum_indices {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α→β) :
    (xs.map f).sum=∑ i : Fin xs.length,f (xs.get i) := by
  rw [← List.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map xs f).symm

theorem pin_listing_matrix {n : ℕ} (p : PauliListing n) (W : ℕ) :
    let m := p.fields.length
    splitMatrix n m ((pinListing p W).matrixWith localA)=
      transverseOutput p.diagonalPart (fun i => (p.fields.get i).2) (fun i => ((p.fields.get i).1:ℝ)) W := by
  let m := p.fields.length
  let E : Config (n+m) ≃ Config n × Config m := (Fin.appendEquiv n m).symm
  let phi : QMatrix (n+m) ≃ₐ[ℂ] Matrix (Config n × Config m) (Config n × Config m) ℂ := reindexAlgEquiv ℂ ℂ E
  have re (A : QMatrix (n+m)) : phi A=splitMatrix n m A := rfl
  have linear (c : ℝ) (A : QMatrix (n+m)) : phi (c • A)=c • phi A := rfl
  have left (e : WitnessPair (Fin n)) : splitMatrix n m (localZZ (e.first.castAdd m) (e.second.castAdd m)) =
      localZZ e.first e.second ⊗ₖ (1 : QMatrix m) := by
    have eq := term_padding m (Term.zz e.first e.second e.distinct)
    change localZZ (e.first.castAdd m) (e.second.castAdd m)=_ at eq
    rw [eq]; ext ⟨x,a⟩ ⟨y,b⟩; simp [splitMatrix,padMatrix,Term.matrix]
  change phi _=_
  simp only [PauliListing.matrixWith,PauliListing.diagonalPart,pinListing,List.map_append,List.map_map,
    List.sum_append,List.map_ofFn,List.sum_ofFn,map_add,map_sum]
  simp only [list_sum_indices,map_sum,linear,Function.comp_apply,leftPair,crossPair,re]
  have spread {k : ℕ} (A : Fin k→QMatrix (n+m)) : splitMatrix n m (∑ i,A i)=∑ i, splitMatrix n m (A i) := map_sum phi _ _
  have mult (c : ℝ) (A : QMatrix (n+m)) : splitMatrix n m (c • A)=c • splitMatrix n m A := rfl
  simp only [spread,mult]
  have cross (u : Fin n) (i : Fin p.fields.length) := (split_ising_couplings u u i).1
  dsimp only [m] at left ⊢
  simp only [(split_left_paulis _).2.2,(split_right_paulis _).2.2,left,cross]
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [transverseOutput,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,kronecker_apply,
    PauliListing.diagonalPart,list_sum_indices,Finset.sum_add_distrib,Finset.sum_mul,Complex.real_smul]
  push_cast; simp only [mul_assoc,Finset.sum_mul]; abel

theorem listing_diagonal_hermitian {n : ℕ} (p : PauliListing n) : p.diagonalPart.IsHermitian := by
  unfold PauliListing.diagonalPart; rw [list_sum_indices]; apply isSelfAdjoint_sum; intro i _
  apply IsSelfAdjoint.smul (show IsSelfAdjoint ((p.bonds.get i).1:ℝ) from rfl)
  apply isHermitian_diagonal_iff.mpr
  intro x; unfold zSign; split_ifs <;> norm_num [IsSelfAdjoint]

theorem positive_ising_to_weighted_wire {n : ℕ} (p : PauliListing n) (a b B : ℚ) (ab : a<b)
    (positive : p.nonnegative) (bound : ∀ i,5/4*(p.fields.get i).1≤B) :
    let m := p.fields.length
    let E := matrixGround (p.matrixWith (fun i => -pauliX i))
    let W := commonPinWeight m B ((b-a)/8)
    let β : ℚ := -(5/4*W*m)
    let y := pinWire p a b B
    |weightedEnergy y-(E+β)|≤(((b-a)/8:ℚ):ℝ) ∧
    (E≤a → weightedEnergy y≤y.2.2.2.1.value) ∧ ((b:ℝ)≤E → (y.2.2.2.2.value:ℝ)≤weightedEnergy y) ∧
    3/4*(b-a)≤y.2.2.2.2.value-y.2.2.2.1.value ∧
    (m=0 → weightedEnergy y=E ∧ y.2.2.2.1.value=a ∧ y.2.2.2.2.value=b) := by
  let m := p.fields.length
  let u := fun i : Fin m => (p.fields.get i).2
  let h := fun i : Fin m => (p.fields.get i).1
  let D := p.diagonalPart
  have herm := listing_diagonal_hermitian p
  let W := commonPinWeight m B ((b-a)/8)
  let th := transverseThresholds m a b W
  have input : p.matrixWith (fun i => -pauliX i)=transverseInput D u (fun i => (h i:ℝ)) := by
    simp only [PauliListing.matrixWith,list_sum_indices,smul_neg,Finset.sum_neg_distrib,transverseInput,D,u,h]; abel
  have target := pin_listing_matrix p W
  have ah : ((pinListing p W).matrixWith localA).IsHermitian := by
    unfold PauliListing.matrixWith; rw [list_sum_indices]
    apply IsHermitian.add _ (listing_diagonal_hermitian _)
    apply isSelfAdjoint_sum; intro i _
    exact (a_hermitian _).smul (show IsSelfAdjoint (((pinListing p W).fields.get i).1:ℝ) from rfl)
  have eq : weightedEnergy (pinWire p a b B)=matrixGround (transverseOutput D u (fun i => (h i:ℝ)) W) := by
    rw [weightedEnergy,pinWire,weighted_listing_matrix,← target]
    exact (reindex_ground (Fin.appendEquiv n m).symm _ ah).symm
  have result := transverse_both_branches D herm u h a b B ab (fun i => positive.1 _ (p.fields.get_mem i)) bound
  have actual : weightedEnergy (pinWire p a b B)=transverseResultEnergy D u h W := by
    rw [eq]; unfold transverseResultEnergy; split_ifs with zero
    · have no : ∀ i : Fin m, False := by intro i; have := i.isLt; omega
      have empty : IsEmpty (Fin m) := ⟨no⟩
      haveI := empty
      simp only [transverseOutput,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      exact isolated_register D herm
    · rfl
  dsimp only at result ⊢
  rw [input,actual]
  simp only [pinWire,PauliListing.wire,fractionOf_value,Rat.cast_neg,← sub_eq_add_neg]
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,fun h0 =>
    ⟨(result.2.2.2.2.1 h0).2,congrArg Prod.fst (result.2.2.2.2.1 h0).1,congrArg Prod.snd (result.2.2.2.2.1 h0).1⟩⟩
end HYM072
