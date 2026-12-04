import Formal.CoinCircuit
import Formal.Proof.CoinBits
import Formal.Proof.CoinIntervals
import Formal.Proof.InPlaceCircuit
import Mathlib.Tactic
namespace HYM072
namespace CoinTable
open Circuit
variable {R : ℕ} (T : CoinTable (2^R))

private theorem coin_bits (q : CoinConfig R) (j : ℕ) (h : j<R) :
    (coinBitExpr R j).eval (coinConfigBits q)=(BitVec.ofFin q.2.2).getLsbD j := by
  simp only [coinBitExpr,h,dite_true,Expr.eval]; exact (config_wire_values q).1 ⟨j,h⟩

private theorem row_bits (q : CoinConfig R) (j : ℕ) (h : j<2) :
    (rowBitExpr R j).eval (coinConfigBits q)=(BitVec.ofFin (w:=2) q.2.1).getLsbD j := by
  simp only [rowBitExpr,h,dite_true,Expr.eval]; exact (config_wire_values q).2.1 ⟨j,h⟩

private theorem old_bits (q : CoinConfig R) (i : ℕ) (hi : i<R+2) :
    (oldBit R i).eval (coinConfigBits q)=(registerRank q.2).getLsbD i := by
  rw [(register_rank_bits q.2 i).2,oldBit]
  split_ifs with h
  · exact coin_bits q _ h
  · exact row_bits q _ (by omega)

private theorem condition_correct (q : CoinConfig R) (k : Fin 4×Fin 4) :
    (T.rowCondition k).eval (coinConfigBits q)=true ↔ T.intervalTest k q.2 := by
  simp only [rowCondition,Expr.eval,BinOp.apply,interval_formula _ _ _ _ _ (row_bits q),
    interval_formula _ _ _ _ _ (coin_bits q),Bool.and_eq_true,decide_eq_true_eq]
  change (k.1.val≤q.2.1.val ∧ q.2.1.val<k.1.val+1) ∧ _ ↔ q.2.1=k.1 ∧ _
  constructor
  · rintro ⟨⟨a,b⟩,h⟩; exact ⟨Fin.ext (by omega),h⟩
  · rintro ⟨e,h⟩; rw [e]; exact ⟨⟨le_rfl,Nat.lt_succ_self _⟩,h⟩

private theorem moved_bit_value (q : CoinConfig R) (k : Fin 4×Fin 4) (i : ℕ) (h : i<R+2) :
    (T.movedBit k i).eval (coinConfigBits q)=(registerRank (k.2,(T.translatedCoin k.1 k.2 q.2.2).toFin)).getLsbD i := by
  rw [(register_rank_bits _ i).2,movedBit]
  split_ifs with ic eq
  · change _=(T.translatedCoin k.1 k.2 q.2.2).getLsbD i
    rw [translatedCoin,if_pos eq]
    apply constant_adder_formula (i:=⟨i,ic⟩)
    intro j hj; simp [Expr.eval,coin_bits q j hj,BitVec.getLsbD_not,hj]
  · change _=(T.translatedCoin k.1 k.2 q.2.2).getLsbD i
    rw [translatedCoin,if_neg eq]; exact constant_adder_formula _ _ _ _ ⟨i,ic⟩ (coin_bits q)
  · rfl

theorem partner_bit_formula (q : CoinConfig R) (i : ℕ) (hi : i<R+2) :
    (T.partnerBit i).eval (coinConfigBits q)=(registerRank (T.mate q.2)).getLsbD i := by
  classical
  let fold := fun (ks : List (Fin 4×Fin 4)) => ks.foldr (fun k prev => selectExpr (T.rowCondition k) (T.movedBit k i) prev) (oldBit R i)
  have check (ks : List (Fin 4×Fin 4)) :
      (fold ks).eval (coinConfigBits q)=
      (if ∃ k∈ks, T.intervalTest k q.2 then (registerRank (T.mate q.2)).getLsbD i else (registerRank q.2).getLsbD i) := by
    classical
    induction ks with
    | nil => simpa [fold] using old_bits q i hi
    | cons k ks ih =>
      change (selectExpr _ _ (fold ks)).eval _=_
      rw [selection_value,ih]
      by_cases matchK : T.intervalTest k q.2
      · have ok := (condition_correct T q k).mpr matchK
        simp [ok,matchK,show ∃ j∈k::ks, T.intervalTest j q.2 from ⟨k,by simp,matchK⟩,
          moved_bit_value T q k i hi,T.active_interval_action k q.2 matchK]
      · have no : (T.rowCondition k).eval (coinConfigBits q)=false := by simpa [← Bool.not_eq_true] using
          (fun ok => matchK ((condition_correct T q k).mp ok))
        simp [no,List.exists_mem_cons_iff,matchK]
  classical
  rw [partnerBit]
  change (fold pairs).eval _=_
  rw [check]
  split_ifs with active
  · rfl
  · push_neg at active
    have none (k : Fin 4×Fin 4) := active k (by simp [pairs])
    rw [T.idle_interval_action _ none]
end CoinTable
end HYM072
