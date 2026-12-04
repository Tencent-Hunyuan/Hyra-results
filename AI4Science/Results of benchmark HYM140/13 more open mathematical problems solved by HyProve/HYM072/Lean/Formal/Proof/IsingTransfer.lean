import Formal.IsingTransfer
import Formal.Proof.AntiferroWire
import Formal.Proof.WireLength
import Mathlib.Tactic
namespace HYM072
open Matrix Encoding

theorem pauli_coefficient_bound {n : ℕ} (p : PauliListing n) :
    0 ≤ isingBudget p ∧ (∀ z∈p.fields, |z.1| ≤ isingBudget p) ∧ (∀ z∈p.bonds,|z.1| ≤ isingBudget p) := by
  have mass {α : Type} (f : α→ℚ) (xs : List α) :
      0≤(xs.map (fun z => |f z|)).sum ∧ ∀ z∈xs,|f z|≤(xs.map (fun z => |f z|)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      exact ⟨add_nonneg (abs_nonneg _) ih.1,fun z h => by rcases h with rfl|h; linarith [ih.1]; linarith [abs_nonneg (f x),ih.2 z h]⟩
  have l := mass Prod.fst p.fields
  have r := mass Prod.fst p.bonds
  unfold isingBudget
  exact ⟨add_nonneg l.1 r.1,fun z hz => by linarith [l.2 z hz,r.1],fun z hz => by linarith [r.2 z hz,l.1]⟩

theorem signed_to_weighted_transfer {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b)
    (fields : ∀ z∈p.fields,0≤z.1) :
    let z := signedToWeighted p a b
    let E := matrixGround (p.matrixWith negativeX)
    weightedField.decode (weightedField.write z)=some z ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value ∧
    (∀ q u,(q,u)∈z.2.1 → u<z.1 ∧ 0≤q.value) ∧
    ∀ q u v,(q,(u,v))∈z.2.2.1 → u<z.1 ∧ v<z.1 ∧ u≠v ∧ 0≤q.value := by
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  let y := antiferroListing p d
  let th := antiferroThresholds p a b d
  let B := 5/4*isingBudget y
  let W := commonPinWeight y.fields.length B ((th.2-th.1)/8)
  let z := signedToWeighted p a b
  obtain ⟨yn,_,yes,no,gap⟩ := antiferromagnetic_listing_transfer p a b ab fields
  change th.2-th.1=(b-a)/2 at gap
  have pos : th.1<th.2 := by linarith
  have maxW (i : Fin y.fields.length) : 5/4*(y.fields.get i).1≤B := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (le_abs_self _).trans ((pauli_coefficient_bound y).2.1 _ (y.fields.get_mem i))
  obtain ⟨_,yes',no',gap',_⟩ := positive_ising_to_weighted_wire y th.1 th.2 B pos yn maxW
  change (3/4:ℚ)*(th.2-th.1)≤z.2.2.2.2.value-z.2.2.2.1.value at gap'
  have nn := pin_listing_positive y yn W
  refine ⟨decode_written weighted_codec _,fun h => yes' (yes h),fun h => no' (no h),?_,?_,?_⟩
  · change 3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value; linarith
  · intro q i mem
    obtain ⟨item,hm,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨item.2.isLt,(fractionOf_value _).symm ▸ nn.1 item hm⟩
  · intro q u v mem
    obtain ⟨item,hm,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨item.2.first.isLt,item.2.second.isLt,fun e => item.2.distinct (Fin.ext e),(fractionOf_value _).symm ▸ nn.2 item hm⟩
end HYM072
