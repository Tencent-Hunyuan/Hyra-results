import Formal.WeightedListing
import Formal.Proof.Expansion
import Mathlib.Tactic
namespace HYM072
open Matrix Encoding

theorem weighted_listing_matrix {n : ℕ} (p : PauliListing n) (a b : ℚ) :
    weightedMatrix (weightedWireTerms (p.wire a b))=p.matrixWith localA := by
  obtain ⟨as,es⟩ := p
  have linear : (weightedSupports (readLinearSupport n) (as.map (fun z => (fractionOf z.1,z.2.val)))).map
      (fun z => (z.1:ℂ) • z.2.matrix)=as.map (fun z => (z.1:ℝ) • localA z.2) := by
    induction as with
    | nil => rfl
    | cons z xs ih =>
      simp only [List.map_cons,weightedSupports,List.filterMap_cons,readLinearSupport,z.2.isLt,dite_true,Option.map_some,
        Option.elim_some,List.cons.injEq,Term.matrix,fractionOf_value] at ih ⊢
      exact ⟨rfl,ih⟩
  have bonds : (weightedSupports (readPairSupport n) (es.map (fun z => (fractionOf z.1,(z.2.first.val,z.2.second.val))))).map
      (fun z => (z.1:ℂ) • z.2.matrix)=es.map (fun z => (z.1:ℝ) • localZZ z.2.first z.2.second) := by
    induction es with
    | nil => rfl
    | cons z xs ih =>
      have test : z.2.first.val<n ∧ z.2.second.val<n ∧ z.2.first.val≠z.2.second.val :=
        ⟨z.2.first.isLt,z.2.second.isLt,fun h => z.2.distinct (Fin.ext h)⟩
      have parsed : readPairSupport n (z.2.first.val,z.2.second.val)=some (.zz z.2.first z.2.second z.2.distinct) := by simp [readPairSupport,test]
      simp only [List.map_cons,weightedSupports,List.filterMap_cons,parsed,Option.map_some,
        Option.elim_some,List.cons.injEq,Term.matrix,fractionOf_value] at ih ⊢
      exact ⟨rfl,ih⟩
  unfold weightedMatrix weightedWireTerms PauliListing.wire PauliListing.matrixWith PauliListing.diagonalPart
  simp only [List.map_append,List.sum_append,linear,bonds]

theorem pin_listing_positive {n : ℕ} (p : PauliListing n) (h : p.nonnegative) (W : ℕ) :
    (pinListing p W).nonnegative := by
  constructor
  · intro z hz
    rcases List.mem_append.mp hz with a|b
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a; exact h.1 w hw
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b; positivity
  · intro z hz
    rcases List.mem_append.mp hz with a|b
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a; exact h.2 w hw
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b
      exact mul_nonneg (by norm_num) (h.1 _ (p.fields.get_mem i))
end HYM072
