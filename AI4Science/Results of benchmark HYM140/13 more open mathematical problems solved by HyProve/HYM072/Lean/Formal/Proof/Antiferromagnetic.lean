import Formal.Antiferromagnetic
import Formal.Proof.PinWire
import Formal.Proof.IsingCouplings
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker

theorem pauli_listing_hermitian {n : ℕ} (p : PauliListing n) (O : Fin n→QMatrix n)
    (h : ∀ i,(O i).IsHermitian) : (p.matrixWith O).IsHermitian := by
  apply IsHermitian.add _ (listing_diagonal_hermitian _)
  rw [list_sum_indices]; apply isSelfAdjoint_sum; intro i _
  exact (h _).smul (show IsSelfAdjoint ((p.fields.get i).1:ℝ) from rfl)

theorem positive_core_rows {n : ℕ} (p : PauliListing n) (x : Config n) :
    (∑ y, ‖(positiveCore p).matrixWith negativeX x y‖)≤(isingBudget p:ℝ) := by
  have triangle {k : ℕ} (A : Fin k→QMatrix n) (f : Fin k→ℝ)
      (row : ∀ i,(∑ y,‖A i x y‖)≤f i) : (∑ y,‖(∑ i,A i) x y‖)≤∑ i,f i := by
    simp only [Matrix.sum_apply]
    apply (Finset.sum_le_sum (fun y _ => norm_sum_le _ _)).trans
    rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun i _ => row i)
  have lin (z : ℚ×Fin n) : (∑ y, ‖((|z.1|:ℝ) • negativeX z.2) x y‖)=|(z.1:ℝ)| := by
    have px (y : Config n) : pauliX z.2 x y=if flipBit z.2 x=y then 1 else 0 := by
      simp [pauliX,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,flipPerm,eq_comm]
    rw [Finset.sum_eq_single (flipBit z.2 x)]
    · simp [negativeX,Matrix.smul_apply,px,norm_smul,Real.norm_eq_abs]
    · intro y _ h; simp [negativeX,Matrix.smul_apply,px,Ne.symm h]
    · simp
  have zz (z : ℚ×WitnessPair (Fin n)) :
      (∑ y, ‖((max (z.1:ℝ) 0) • localZZ z.2.first z.2.second) x y‖)≤|(z.1:ℝ)| := by
    simp only [Matrix.smul_apply,norm_smul,localZZ,diagonal_apply]
    rw [Finset.sum_eq_single x]
    · cases a : x z.2.first <;> cases b : x z.2.second <;>
        simp [zSign,a,b,Real.norm_eq_abs,abs_of_nonneg (le_max_right (z.1:ℝ) 0),max_le_iff,le_abs_self]
    · intro y _ ne; simp [Ne.symm ne]
    · simp
  unfold PauliListing.matrixWith PauliListing.diagonalPart positiveCore isingBudget
  simp only [List.map_map,list_sum_indices,Function.comp_apply,Matrix.add_apply,Rat.cast_add,Rat.cast_sum,
    Rat.cast_max,Rat.cast_zero,Rat.cast_abs]
  apply (Finset.sum_le_sum fun y _ => norm_add_le _ _).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add (triangle _ _ (fun i => (lin (p.fields.get i)).le)) (triangle _ _ (fun i => zz (p.bonds.get i)))

theorem signed_listing_decomposition {n : ℕ} (p : PauliListing n) (h : ∀ z∈p.fields,0≤z.1) :
    isingLogical ((positiveCore p).matrixWith negativeX) (fun i => (negativeWeight p i:ℝ))
      (fun i => (p.bonds.get i).2.first) (fun i => (p.bonds.get i).2.second) = p.matrixWith negativeX := by
  simp only [isingLogical,PauliListing.matrixWith,PauliListing.diagonalPart,positiveCore,negativeWeight,
    List.map_map,Function.comp_apply,list_sum_indices]
  have linear (i : Fin p.fields.length) : |(p.fields.get i).1|=(p.fields.get i).1 := abs_of_nonneg (h _ (p.fields.get_mem i))
  simp_rw [linear]
  rw [add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [← sub_smul]; congr 1
  cases le_total (p.bonds.get i).1 0 with
  | inl lo => simp [max_eq_right lo,max_eq_left (neg_nonneg.mpr lo)]
  | inr hi => simp [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi)]

theorem antiferromagnetic_nonnegative {n : ℕ} (p : PauliListing n) (d : ℕ) (hd : 1≤d) :
    (antiferroListing p d).nonnegative := by
  have d1 : (1:ℚ)≤d := by exact_mod_cast hd
  have pos (i : Fin p.bonds.length) : 0≤negativeWeight p i := le_max_right _ _
  constructor
  · intro z hz; rcases List.mem_append.mp hz with a|b
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a; exact abs_nonneg _
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b
      exact mul_nonneg (pos i) (by nlinarith [sq_nonneg ((d:ℚ)-1)])
  · intro z hz; rcases List.mem_append.mp hz with ab|c
    · rcases List.mem_append.mp ab with a|b
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a; exact le_max_right _ _
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b; exact mul_nonneg (pos i) (by positivity)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp c; exact mul_nonneg (pos i) (by positivity)
end HYM072
