import Formal.SignedScan
import Formal.Proof.SignedTotals
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

private theorem width_from_height (s : Sums) (k : ℕ) (bound : s.height≤2^k) :
    (wordNat s.mass).length≤k+1 ∧ (wordNat s.negative).length≤k+1 ∧ (wordNat s.den).length≤k+1 := by
  have b (n : ℕ) (h : n≤s.height) : (wordNat n).length≤k+1 := by
    have pos : 0<(2:ℕ)^k := by positivity
    simp only [wordNat,List.length_reverse]; apply (payload_fits (by omega)).mpr; rw [pow_succ]; omega
  dsimp only [Sums.height] at b; exact ⟨b _ (by omega),b _ (by omega),b _ (by omega)⟩

theorem record_sums_program (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (xs : List Entry) (t cnt : Bits)
    (b : Base) (s : Sums) (B : ℕ), value cnt=xs.length → cnt.length≤B → xs.length≤B →
    (xs.flatMap (code p)++t).length≤B → (∀ i,(b i).length≤B) → s.height≤2^B → b .tmp=[] →
    Runs a (clean (store b s) (xs.flatMap (code p)++t) cnt) (clean (store b (accum s p xs)) t []) (P.eval B) := by
  obtain ⟨body,F,step⟩ := straight_program (fieldsStep p)
  obtain ⟨a,P,fold⟩ := weighted_prefix_fold p body F
  let U : Polynomial ℕ := 2*Polynomial.X+1
  refine ⟨a,P.comp U,?_⟩; intro xs t cnt b s B eq cntB nB size bb height tmp
  let banks := fun ys => store b (accum s p ys)
  have big : B≤U.eval B := by simp [U]; omega
  have widths (j : ℕ) (i : Aux) : (banks (xs.take j) i).length≤U.eval B := by
    let ys := xs.take j
    have eq := congrArg (fun l : List Entry => (l.flatMap (code p)).length) (List.take_append_drop j xs)
    simp only [List.flatMap_append,List.length_append] at size eq
    have mass := sums_height s p ys B height
    obtain ⟨l,r,d⟩ := width_from_height _ _ mass
    have cap : B+(ys.flatMap (code p)).length+1≤U.eval B := by
      simp only [U,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; dsimp only [ys]; omega
    cases i <;> first | exact (bb _).trans big | exact l.trans cap | exact r.trans cap | exact d.trans cap
  have each (ys : List Entry) (rest : Bits) (e : Entry) (K : ℕ) (width : ∀ i,(parts p (banks ys) rest e i).length≤K) :
      Runs body (parts p (banks ys) rest e) (parts p (banks (ys++[e])) rest e) (F.eval K) := by
    apply step _ _ _ width
    simpa only [banks,accum,List.foldl_append,List.foldl_cons,List.foldl_nil] using accumulate_field b (accum s p ys) p e rest tmp
  simpa only [eval_comp,banks,accum,List.foldl_nil] using fold xs t cnt banks (U.eval B) eq (cntB.trans big) (nB.trans big) (size.trans big) widths each
end HYM072.SignedTotals
