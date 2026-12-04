import Formal.TIMPromise
import Formal.Proof.GeneralTIM
import Formal.Proof.UnitGap
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Encoding Matrix Polynomial
open scoped Kronecker
theorem weighted_padding_ground {n : ℕ} (p : PauliListing n) (a b : ℚ) (k : ℕ) :
    weightedEnergy ((p.pad k).wire a b)=weightedEnergy (p.wire a b) := by
  have h := pauli_listing_hermitian p _ a_hermitian
  have embed (A : QMatrix n) (ha : A.IsHermitian) : matrixGround (padMatrix k A)=matrixGround A := by
    rw [padMatrix,reindex_ground,isolated_register _ ha]
    simp [IsHermitian,conjTranspose_kronecker,ha.eq]
  rw [weightedEnergy,weightedEnergy,weighted_listing_matrix,weighted_listing_matrix,← embed _ h]
  congr 1
  have aa (u : Fin n) : localA (u.castAdd k)=padMatrix k (localA u) := term_padding k (.a u)
  have zz (e : WitnessPair (Fin n)) : localZZ (leftPair k e).first (leftPair k e).second=padMatrix k (localZZ e.first e.second) :=
    term_padding k (.zz e.first e.second e.distinct)
  simp only [PauliListing.matrixWith,PauliListing.diagonalPart,PauliListing.pad,List.map_map,list_sum_indices,
    Function.comp_apply,aa,zz]
  ext x y
  obtain ⟨⟨x,i⟩,rfl⟩ := (Fin.appendEquiv n k).surjective x
  obtain ⟨⟨y,j⟩,rfl⟩ := (Fin.appendEquiv n k).surjective y
  simp only [Equiv.symm_apply_apply,Prod.fst,Prod.snd,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,padMatrix,reindex_apply,submatrix_apply,kronecker_apply,Finset.sum_mul,add_mul,Complex.real_smul,mul_assoc]

theorem bounded_weight_promise {n : ℕ} (p : PauliListing n) (a b : ℚ) (ab : a<b) (pos : p.nonnegative) :
    let z := boundedWeightWire p a b
    WeightedPromise (fun N => N) (fun N => N) (weightedField.write z).length z := by
  let k := weightPadding p a b
  let z := boundedWeightWire p a b
  let N := (weightedField.write z).length
  have enc := (weighted_raw_counts _ z (decode_written weighted_codec _)).1
  change n+k≤N at enc
  have small : k≤N := by omega
  have hK : 1+⌈isingBudget p⌉₊+⌈1/(b-a)⌉₊≤N := small
  have hn : 0<N := by omega
  have budget : isingBudget p≤(N:ℚ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have inverse : 1/(b-a)≤(N:ℚ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have gap : 1/(N:ℚ)≤b-a := by
    rw [div_le_iff₀ (show (0:ℚ)<N by exact_mod_cast hn)]
    simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr ab)).mp inverse
  have lim := pauli_coefficient_bound p
  change 0<(N:ℝ) ∧ 1/(N:ℝ)≤(↑((fractionOf b).value-(fractionOf a).value):ℝ) ∧ _
  refine ⟨by exact_mod_cast hn,by simpa [fractionOf_value] using (Rat.cast_le (K:=ℝ)).mpr gap,?_,?_⟩
  · intro q u hu
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hu
    obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hz
    cases eq
    simp only [fractionOf_value]
    exact ⟨(v.2.castAdd k).isLt,pos.1 v hm,by exact_mod_cast (le_abs_self v.1).trans ((lim.2.1 v hm).trans budget)⟩
  · intro q u v hv
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hv
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hz
    cases eq
    simp only [fractionOf_value]
    let edge := leftPair k e.2
    exact ⟨edge.first.isLt,edge.second.isLt,fun h => edge.distinct (Fin.ext h),pos.2 e hm,
      by exact_mod_cast (le_abs_self e.1).trans ((lim.2.2 e hm).trans budget)⟩

theorem bounded_TIM_source {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let z := boundedTIMWire J t g a b
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    WeightedPromise (fun N => N) (fun N => N) (weightedField.write z).length z ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value := by
  let p := timListing (anchorJ J g) (anchorT t)
  let v := signedDescription p a b
  have haveSource := general_TIM_to_weighted J t g a b ab
  change _ ∧ (_ → weightedEnergy (v.listing.wire v.lower v.upper)≤_) ∧ _ at haveSource
  obtain ⟨_,yes,no,gap,af,bz⟩ := haveSource
  change 3/8*(b-a)≤(fractionOf v.upper).value-(fractionOf v.lower).value at gap
  rw [fractionOf_value,fractionOf_value] at gap
  have legal : v.listing.nonnegative := by
    constructor
    · intro z hz
      have h := af (fractionOf z.1) z.2.val (List.mem_map_of_mem (f:=fun e => (fractionOf e.1,e.2.val)) hz)
      simpa only [fractionOf_value] using h.2
    · intro z hz
      have h := bz (fractionOf z.1) z.2.first.val z.2.second.val (List.mem_map_of_mem
        (f:=fun e => (fractionOf e.1,(e.2.first.val,e.2.second.val))) hz)
      simpa only [fractionOf_value] using h.2.2.2
  have promise := bounded_weight_promise v.listing v.lower v.upper (by linarith) legal
  refine ⟨promise,?_,?_,?_⟩
  · intro h; change weightedEnergy ((v.listing.pad _).wire v.lower v.upper)≤_
    rw [weighted_padding_ground]; exact yes h
  · intro h; change _≤weightedEnergy ((v.listing.pad _).wire v.lower v.upper)
    rw [weighted_padding_ground]; exact no h
  · change 3/8*(b-a)≤(fractionOf v.upper).value-(fractionOf v.lower).value
    simpa only [fractionOf_value] using gap
end HYM072
