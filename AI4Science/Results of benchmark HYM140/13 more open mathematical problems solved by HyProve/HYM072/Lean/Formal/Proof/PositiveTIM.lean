import Formal.PositiveTIM
import Formal.Proof.IsingTransfer
import Formal.Proof.TIMBits
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace HYM072
open Encoding
theorem drop_zero_fields_matrix {n : ℕ} (p : PauliListing n) (O : Fin n→QMatrix n) :
    p.dropZeroFields.matrixWith O=p.matrixWith O := by
  have list (xs : List (ℚ×Fin n)) : ((xs.filter (fun z => z.1≠0)).map (fun z => (z.1:ℝ) • O z.2)).sum=
      (xs.map (fun z => (z.1:ℝ) • O z.2)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : x.1=0 <;> simp_all [List.filter_cons]
  change _+p.diagonalPart=_+p.diagonalPart
  rw [← list p.fields]; rfl

theorem positive_TIM_pin {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b) (pos : p.nonnegative) :
    let z := positivePinOutput p a b
    let E := matrixGround (p.matrixWith negativeX)
    let beta := positivePinOffset p a b
    |weightedEnergy z-(E+beta)|≤(((b-a)/8:ℚ):ℝ) ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/4*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value ∧
    ((∀ u∈p.fields,u.1=0) → z=p.wire a b ∧ weightedEnergy z=E) := by
  let y := p.dropZeroFields
  have same : y.matrixWith negativeX=p.matrixWith negativeX := drop_zero_fields_matrix ..
  have yn : y.nonnegative := ⟨fun z h => pos.1 z (List.mem_filter.mp h).1,pos.2⟩
  have B (i : Fin y.fields.length) : (5/4:ℚ)*(y.fields.get i).1≤5/4*isingBudget y := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (le_abs_self _).trans ((pauli_coefficient_bound y).2.1 _ (y.fields.get_mem i))
  have pin := positive_ising_to_weighted_wire y a b (5/4*isingBudget y) ab yn B
  by_cases empty : y.fields=[]
  · have val (O : Fin n→QMatrix n) : y.matrixWith O=y.diagonalPart := by simp [PauliListing.matrixWith,empty]
    have energy : weightedEnergy (p.wire a b)=matrixGround (p.matrixWith negativeX) := by
      rw [weightedEnergy,weighted_listing_matrix,← drop_zero_fields_matrix p localA,← same,val,val] <;> rfl
    have out : positivePinOutput p a b=p.wire a b := by change (if y.fields.isEmpty then _ else _)=_; simp [empty]
    have beta : positivePinOffset p a b=0 := by change -(5/4*_*(y.fields.length:ℚ))=0; simp [empty]
    dsimp only; rw [out,beta,energy]
    simp only [Rat.cast_zero,add_zero,sub_self,abs_zero,PauliListing.wire,fractionOf_value]
    exact ⟨by exact_mod_cast (show (0:ℚ)≤(b-a)/8 by linarith),id,id,by linarith,fun _ => ⟨by trivial,by trivial⟩⟩
  · have out : positivePinOutput p a b=pinWire y a b (5/4*isingBudget y) := by
      change (if y.fields.isEmpty then _ else pinWire y a b (5/4*isingBudget y))=_; simp [empty]
    have nz : ¬∀ u∈p.fields,u.1=0 := by
      intro all; apply empty; apply List.eq_nil_iff_forall_not_mem.mpr; intro z h
      obtain ⟨mem,ne⟩ := List.mem_filter.mp h
      simp [all z mem] at ne
    dsimp only at pin ⊢
    change y.matrixWith (fun i => -pauliX i)=p.matrixWith negativeX at same
    rw [same] at pin
    rw [out]
    exact ⟨pin.1,pin.2.1,pin.2.2.1,pin.2.2.2.1,fun h => (nz h).elim⟩
end HYM072
