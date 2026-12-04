import Formal.CoinBits
import Formal.Proof.BinaryFormula
import Mathlib.Tactic
namespace HYM072

theorem word_from_bits_read (f : Fin w→Bool) (i : Fin w) :
    (wordFromBits f).getLsbD i.val=f i := by
  rw [wordFromBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]; simp [List.getD_eq_getElem?_getD]

theorem config_wire_values (q : CoinConfig R) :
    (∀ i, coinConfigBits q (coinWire R i)=q.2.2.val.testBit i.val) ∧
    (∀ i, coinConfigBits q (rowWire R i)=q.2.1.val.testBit i.val) ∧ coinConfigBits q (outputWire R)=q.1 := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · simp [coinConfigBits,coinWire,i.isLt]
  · simp [coinConfigBits,rowWire,i.isLt]
  · simp [coinConfigBits,outputWire]

theorem config_encoding_inverse (x : Fin (R+3)→Bool) (q : CoinConfig R) :
    coinConfigBits (configFromBits R x)=x ∧ configFromBits R (coinConfigBits q)=q := by
  constructor
  · funext j
    by_cases h : j.val<R
    · let i : Fin R := ⟨j.val,h⟩
      have get := word_from_bits_read (x ∘ coinWire R) i
      simp only [coinConfigBits,h,ite_true,configFromBits]; exact get
    · by_cases u : j.val<R+2
      · let i : Fin 2 := ⟨j.val-R,by omega⟩
        have eq : rowWire R i=j := Fin.ext (by dsimp [rowWire,i]; omega)
        have get := word_from_bits_read (x ∘ rowWire R) i
        change _=x (rowWire R i) at get
        rw [eq] at get
        simp only [coinConfigBits,h,ite_false,u,ite_true,configFromBits]; exact get
      · have eq : outputWire R=j := Fin.ext (by dsimp [outputWire]; omega)
        simp [coinConfigBits,h,u,configFromBits,eq]
  · obtain ⟨coin,row,out⟩ := config_wire_values q
    refine Prod.ext out (Prod.ext ?_ ?_)
    · apply congrArg BitVec.toFin (a₁:=_ ) (a₂:=BitVec.ofFin (w:=2) q.2.1)
      apply BitVec.eq_of_getLsbD_eq
      intro i hi; rw [word_from_bits_read _ ⟨i,hi⟩]; exact row _
    · apply congrArg BitVec.toFin (a₁:=_ ) (a₂:=BitVec.ofFin q.2.2)
      apply BitVec.eq_of_getLsbD_eq
      intro i hi; rw [word_from_bits_read _ ⟨i,hi⟩]; exact coin _

theorem register_rank_bits (p : Fin 4 × Fin (2^R)) (j : ℕ) :
    (registerRank p).toNat=(finProdFinEquiv p).val ∧
    (registerRank p).getLsbD j=(if j<R then p.2.val.testBit j else p.1.val.testBit (j-R)) := by
  have bound := (finProdFinEquiv p).isLt
  have h : 2^R*p.1.val+p.2.val<2^(R+2) := by simpa [finProdFinEquiv,pow_add,Nat.mul_comm,Nat.add_comm] using bound
  have val : (registerRank p).toNat=2^R*p.1.val+p.2.val := by simp [registerRank,Nat.mod_eq_of_lt h]
  exact ⟨val.trans (Nat.add_comm ..),by rw [BitVec.getLsbD,val,Nat.testBit_two_pow_mul_add _ p.2.isLt]⟩

namespace Circuit
theorem selection_value (p a b : Expr ι) (f : ι→Bool) :
    (selectExpr p a b).eval f=(if p.eval f then a.eval f else b.eval f) := by
  cases h : p.eval f <;> simp [selectExpr,Expr.eval,BinOp.apply,h]

theorem word_comparison (a b : ℕ→Expr ι) (x y : BitVec w) (f : ι→Bool)
    (bits : ∀ j<w, (a j).eval f=x.getLsbD j ∧ (b j).eval f=y.getLsbD j) :
    (lessWord a b w).eval f=decide (x.toNat<y.toNat) := by
  have carry (i : ℕ) (h : i≤w) : (pairCarry a b i).eval f=BitVec.carry i x (~~~y) true := by
    induction i with
    | zero => simp [pairCarry,Expr.eval]
    | succ i ih =>
      have lt : i<w := by omega
      rw [pairCarry,BitVec.carry_succ]
      simp only [Expr.eval,BinOp.apply,ih (by omega),(bits i lt).1,(bits i lt).2,BitVec.getLsbD_not,lt,decide_true,Bool.true_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x (~~~y) true <;> decide
  simp only [lessWord,Expr.eval,carry _ le_rfl,← BitVec.ult_eq_not_carry,BitVec.ult]

theorem comparison_nodes (a b : ℕ→Expr ι) (w L : ℕ) (h : ∀ i<w, (a i).nodes≤L ∧ (b i).nodes≤L) :
    (lessWord a b w).nodes≤2+w*(4*L+8) := by
  suffices ∀ k≤w, (pairCarry a b k).nodes≤1+k*(4*L+8) by
    have := this w le_rfl; change 1+_≤_; omega
  intro k
  induction k with
  | zero => simp [pairCarry,Expr.nodes]
  | succ k ih =>
    intro le
    obtain ⟨a₁,b₁⟩ := h k (by omega); have prior := ih (by omega)
    simp only [pairCarry,Expr.nodes]; nlinarith only [a₁,b₁,prior]
end Circuit
end HYM072
