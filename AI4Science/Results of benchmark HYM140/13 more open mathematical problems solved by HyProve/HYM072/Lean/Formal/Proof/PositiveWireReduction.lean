import Formal.PositiveWireReduction
import Formal.Proof.PinSemantics
import Formal.Proof.PinSettings
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace HYM072.PinRows
open Encoding WeightSummary WeightedRecords PinArithmetic Polynomial

private theorem represented_ground (w : WeightedWire) {n : ℕ} (p : PauliListing n) (size : w.1=n)
    (single : valuesOf w.2.1=physicalFields p) (pair : valuesOf w.2.2.1=physicalBonds p) (a b : ℚ) :
    weightedEnergy w=weightedEnergy (p.wire a b) := by
  obtain ⟨m,xs,es,l,u⟩ := w; dsimp only at size; subst m
  exact ground_from_records p xs es l u single pair

private theorem transported_cap {β γ : Type} (q : γ→ℚ) (tag : γ→β)
    (ys : List γ) (xs : List (Fraction×β)) (L : ℕ)
    (e : ys.map (fun i => (q i,tag i))=valuesOf xs) (bound : coefficientCap L xs) :
    ∀ v∈ys,0≤q v ∧ q v≤L := by
  intro v hv
  have mem := List.mem_map_of_mem (f:=fun i => (q i,tag i)) hv
  rw [e] at mem
  obtain ⟨a,ha,he⟩ := List.mem_map.mp mem
  have w : a.1.value=q v := congrArg Prod.fst he
  rw [← w]; exact bound a ha

theorem raw_pin_energy (z : WeightedWire) (L : ℕ) (ab : z.2.2.2.1.value<z.2.2.2.2.value)
    (us : ∀ e∈z.2.1,e.2<z.1) (es : ∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2)
    (fs : coefficientCap L z.2.1) (bs : coefficientCap L z.2.2.1) :
    let w := encodedOutput z L
    let g := WeightSummary.gap z
    |weightedEnergy w-(transverseEnergy z+pinOffset z L)|≤((g/8:ℚ):ℝ) ∧
    (transverseEnergy z≤z.2.2.2.1.value → weightedEnergy w≤w.2.2.2.1.value) ∧
    ((z.2.2.2.2.value:ℝ)≤transverseEnergy z → (w.2.2.2.2.value:ℝ)≤weightedEnergy w) ∧
    3/4*g≤WeightSummary.gap w ∧ (numActive z=0 → w=z ∧ weightedEnergy w=transverseEnergy z) := by
  let p := sourceListing z; let y := p.dropZeroFields
  let a := z.2.2.2.1.value; let b := z.2.2.2.2.value
  let m := numActive z; let W := weightAt z L
  have ⟨sing,bond⟩ := source_labels z us es
  have fc := transported_cap Prod.fst (fun x : ℚ×Fin z.1 => x.2.val) p.fields z.2.1 L sing fs
  have bc := transported_cap Prod.fst (fun x : ℚ×WitnessPair (Fin z.1) => (x.2.first.val,x.2.second.val)) p.bonds z.2.2.1 L bond bs
  have pos : y.nonnegative := ⟨fun x h => (fc x (List.mem_filter.mp h).1).1,fun x h => (bc x h).1⟩
  have cap (i : Fin y.fields.length) : (5/4:ℚ)*(y.fields.get i).1≤5/4*L :=
    mul_le_mul_of_nonneg_left (fc _ (List.mem_filter.mp (y.fields.get_mem i)).1).2 (by norm_num)
  have ml : m=y.fields.length := (kept_labels z p sing).2
  have input : matrixGround (y.matrixWith negativeX)=transverseEnergy z := congrArg matrixGround (drop_zero_fields_matrix p negativeX)
  by_cases empty : m=0
  · have out : encodedOutput z L=z := by simp [encodedOutput,show numActive z=0 from empty]
    have em : y.fields=[] := List.length_eq_zero_iff.mp (ml.symm.trans empty)
    have eq : weightedEnergy z=transverseEnergy z := by
      rw [represented_ground z p rfl sing.symm bond.symm a b,weightedEnergy,weighted_listing_matrix,←drop_zero_fields_matrix p localA,←input]
      change matrixGround (y.matrixWith localA)=matrixGround (y.matrixWith negativeX)
      simp [PauliListing.matrixWith,em]
    dsimp only; rw [out,eq]
    have zero : pinOffset z L=0 := by simp [pinOffset,show numActive z=0 from empty]
    rw [zero]; simp only [Rat.cast_zero,add_zero,sub_self,abs_zero]
    have gapPos : 0<WeightSummary.gap z := sub_pos.mpr ab
    refine ⟨by positivity,id,id,by linarith,fun _ => ⟨trivial,trivial⟩⟩
  · have live : numActive z≠0 := empty
    have yn : y.fields.length≠0 := ml ▸ live
    let w := encodedOutput z L
    let q := (pinListing y W).pad (inputSize z)
    obtain ⟨ff,bb⟩ := pin_records z p L sing bond
    have spec := positive_ising_to_weighted_wire y a b (5/4*L) ab pos cap
    let g := b-a
    have changeW : commonPinWeight y.fields.length (5/4*L) (g/8)=W := by rw [←ml]; rfl
    have phys : weightedEnergy w=weightedEnergy (pinWire y a b (5/4*L)) := by
      have sx : w.1=z.1+y.fields.length+inputSize z := by simp [w,encodedOutput,live,←ml,m]
      rw [represented_ground w q sx (by simpa only [w,encodedOutput,if_neg live] using ff)
        (by simpa only [w,encodedOutput,if_neg live] using bb) a b,weighted_padding_ground]
      unfold pinWire; change weightedEnergy ((pinListing y W).wire a b)=weightedEnergy ((pinListing y (commonPinWeight y.fields.length (5/4*L) (g/8))).wire _ _)
      rw [changeW]; rfl
    have E : matrixGround (y.matrixWith (fun i => -pauliX i))=transverseEnergy z := input
    dsimp only at spec ⊢
    rw [E] at spec
    change commonPinWeight y.fields.length (5/4*L) ((b-a)/8)=W at changeW
    have th (hi : Bool) := (pin_limits_encoded z L hi).2
    have lo : w.2.2.2.1.value=a+g/8-5/4*W*m := by
      simpa only [w,encodedOutput,if_neg live,Bool.false_eq_true,if_false,g,a,b,W,m,WeightSummary.gap] using th false
    have up : w.2.2.2.2.value=b-g/8-5/4*W*m := by simpa only [w,encodedOutput,if_neg live,if_true,g,a,b,W,m,WeightSummary.gap] using th true
    have pinLo : (pinWire y a b (5/4*L)).2.2.2.1.value=w.2.2.2.1.value := by
      simp only [pinWire,changeW,transverseThresholds,if_neg yn,PauliListing.wire,fractionOf_value,lo,ml]; rfl
    have pinHi : (pinWire y a b (5/4*L)).2.2.2.2.value=w.2.2.2.2.value := by
      simp only [pinWire,changeW,transverseThresholds,if_neg yn,PauliListing.wire,fractionOf_value,up,ml]; rfl
    rw [pinLo,pinHi,←phys] at spec
    refine ⟨?_,spec.2.1,spec.2.2.1,spec.2.2.2.1,fun h => (empty h).elim⟩
    simpa only [pinOffset,←ml,w,W,m,a,b,weightAt,WeightSummary.gap] using spec.1
end HYM072.PinRows
