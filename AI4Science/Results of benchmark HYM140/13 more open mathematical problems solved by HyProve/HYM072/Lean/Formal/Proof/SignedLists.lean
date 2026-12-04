import Formal.SignedLists
import Formal.Proof.SignedRows
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem signed_record_width (k : Kind) (n d j B : ℕ) (e : Entry)
    (raw : (code k.inputPair e).length≤B) (nodes : n≤B) (index : j≤B) (scale : (wordNat d).length≤B) :
    (code k.outputPair (k.record n d j e)).length≤30*(B+1) := by
  have mag : (payload e.1.numerator).length≤B := by
    simp only [code,Fraction.bits,List.length_append,List.length_singleton,uint_size] at raw; omega
  have den : (uint e.1.denominator).length≤B := by simp only [code,Fraction.bits,List.length_append] at raw; omega
  have first : (uint e.2.1).length≤B := by simp only [code,labelBytes,List.length_append] at raw; omega
  have norm : e.1.numerator<2^(B+1) := (payload_fits (by omega)).mp (by omega)
  have sb : d<2^(B+1) := (payload_fits (by omega)).mp (by simpa [wordNat] using scale.trans (Nat.le_succ B))
  let z := 2^(B+1)
  have zp : 0<z := by dsimp [z]; positivity
  have f : k.factor e.1.negative d≤z*z := by
    have mul := Nat.mul_le_mul sb.le sb.le
    change d*d≤z*z at mul
    have dd : d≤z := sb.le
    have zz : z≤z*z := by simpa using Nat.mul_le_mul_left z (show 1≤z from zp)
    cases k <;> cases e.1.negative <;> simp [Kind.factor] <;> omega
  have num : (payload (e.1.numerator*k.factor e.1.negative d)).length≤(B+1)+(B+1)+(B+1) := by
    apply (payload_fits (by omega)).mpr
    rw [pow_add,pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ f).trans_lt (Nat.mul_lt_mul_of_pos_right norm (Nat.mul_pos zp zp))
  have nw := crude_uint_size (n+j)
  cases k <;> simp only [Kind.inputPair,code,labelBytes,List.length_append,Bool.false_eq_true,ite_false,ite_true] at raw <;>
    simp only [code,Kind.record,Kind.outputPair,labelBytes,List.length_append,List.length_singleton,Fraction.bits,
      Bool.false_eq_true,ite_false,ite_true,List.length_nil] <;>
    rw [uint_size (e.1.numerator*_)] <;> omega

private theorem bytes_width (k : Kind) (n d B : ℕ) (xs : List Entry) (nodes : n≤B) (len : xs.length≤B)
    (scale : (wordNat d).length≤B) (c : ∀ e∈xs,(code k.inputPair e).length≤B) :
    (k.bytes n d xs).length≤B*(30*(B+1)) := by
  unfold Kind.bytes; rw [List.mapIdx_eq_zipIdx_map,List.flatMap_map]
  apply (chunk_width _ _ _ ?_).trans (Nat.mul_le_mul_right _ (by simpa using len))
  intro e he
  have index := List.snd_lt_of_mem_zipIdx he
  apply signed_record_width _ _ _ _ _ _ (c _ (List.fst_mem_of_mem_zipIdx he)) nodes (by omega) scale

theorem signed_list_writer (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n d B : ℕ) (xs : List Entry) (rest cnt : Bits),
    n≤B → value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code p)++rest).length≤B →
    (∀ i,(b i).length≤B) → value (b .times)=n → b .scale=wordNat d → b .tmp=[] →
    Runs a (clean (progress p b n d []) (xs.flatMap (code p)++rest) cnt) (clean (progress p b n d xs) rest []) (P.eval B) := by
  obtain ⟨body,F,item⟩ := straight_program (writeStep p)
  obtain ⟨a,P,loop⟩ := weighted_prefix_fold p body F
  refine ⟨a,P.comp bankSize,?_⟩; intro b n d B xs rest cnt nodes eq cb count raw ww sn sd tmp
  have dv : value (b .scale)=d := by rw [sd,canonical_nat_value]
  have ds : (wordNat d).length≤B := sd ▸ ww .scale
  have big : B≤bankSize.eval B := by simp [bankSize]; nlinarith
  rw [eval_comp]
  apply loop xs rest cnt (progress p b n d) _ eq (cb.trans big) (count.trans big) (raw.trans big) _ (fun ys t e K w =>
    item _ _ _ w (signed_step_eval p b n d ys e t sn dv tmp))
  intro j i; let ys := xs.take j
  have len : ys.length≤B := by simp [ys]; omega
  have bounds (k : Kind) (pair : k.inputPair=p) : (k.bytes n d ys).length≤B*(30*(B+1)) :=
    bytes_width k n d B ys nodes len ds (fun e he => pair ▸ member_width p xs rest B raw e ((List.take_sublist j xs).subset he))
  have sum (q : Bits) (k : Aux) (cap : q.length≤B*(30*(B+1))) : (q.reverse++b k).length≤bankSize.eval B := by
    have w := ww k; simp [bankSize]; nlinarith
  change (progress p b n d ys i).length≤_
  cases p <;> cases i <;> first | exact (ww _).trans big | exact sum _ _ (bounds _ rfl) |
    (apply (canonical_nat_width ys.length).trans; simp [bankSize]; nlinarith)
end HYM072.SignedTotals
