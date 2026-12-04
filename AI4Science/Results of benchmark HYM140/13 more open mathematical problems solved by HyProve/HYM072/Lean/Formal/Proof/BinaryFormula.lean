import Formal.BinaryFormula
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem carry_formula (bits : ℕ→Expr ι) (c x : BitVec w) (cin : Bool) (env : ι→Bool) (i : ℕ)
    (inputs : ∀ j < i, (bits j).eval env=x.getLsbD j) :
    (carryExpr bits c cin i).eval env=BitVec.carry i x c cin := by
  induction i with
  | zero => simp [carryExpr,Expr.eval]
  | succ i ih =>
    simp only [carryExpr,Expr.eval,BitVec.carry_succ]
    rw [inputs _ (by omega),ih (fun j hj => inputs j (by omega))]
    cases c.getLsbD i <;> cases x.getLsbD i <;> cases BitVec.carry i x c cin <;> decide

theorem constant_adder_formula (bits : ℕ→Expr ι) (c x : BitVec w) (env : ι→Bool) (i : Fin w)
    (inputs : ∀ j<w, (bits j).eval env=x.getLsbD j) :
    (addBit bits c i).eval env=(x+c).getLsbD i := by
  simp only [addBit,Expr.eval,BinOp.apply,BitVec.getLsbD_add i.isLt,inputs _ i.isLt,
    carry_formula bits c x false env i (fun j hj => inputs _ (hj.trans i.isLt))]

theorem compare_constant_formula (bits : ℕ→Expr ι) (x : BitVec w) (c : ℕ) (env : ι→Bool)
    (inputs : ∀ j<w, (bits j).eval env=x.getLsbD j) :
    (lessConst bits w c).eval env=decide (x.toNat<c) := by
  by_cases h : c<2^w
  · simp only [lessConst,h,ite_true,Expr.eval,carry_formula bits _ x true env w inputs,← BitVec.ult_eq_not_carry,
      BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  · have lt := x.isLt
    simp [lessConst,h,Expr.eval,show x.toNat<c by omega]

theorem interval_formula (bits : ℕ→Expr ι) (x : BitVec w) (lo hi : ℕ) (env : ι→Bool)
    (inputs : ∀ j<w, (bits j).eval env=x.getLsbD j) :
    (inInterval bits w lo hi).eval env=decide (lo≤x.toNat ∧ x.toNat<hi) := by
  by_cases h : x.toNat<lo <;> simp [inInterval,Expr.eval,BinOp.apply,compare_constant_formula bits x _ env inputs,h,not_le.mpr,le_of_not_gt]

theorem carry_nodes (bits : ℕ→Expr ι) (c : BitVec w) (cin : Bool) (i L : ℕ)
    (h : ∀ j < i, (bits j).nodes≤L) : (carryExpr bits c cin i).nodes≤1+i*(L+1) := by
  induction i with
  | zero => simp [carryExpr,Expr.nodes]
  | succ i ih =>
    have step := ih (fun j hj => h j (by omega))
    have size := h i (by omega)
    simp only [carryExpr,Expr.nodes,Nat.succ_mul]; omega

theorem arithmetic_formula_sizes (bits : ℕ→Expr ι) (c : BitVec w) (lo hi L : ℕ) (i : Fin w)
    (h : ∀ j<w, (bits j).nodes≤L) :
    (addBit bits c i).nodes≤(w+2)*(L+4) ∧
    (inInterval bits w lo hi).nodes≤2*(w*(L+1)+3)+2 := by
  have carry := carry_nodes bits c false i L (fun j hj => h j (hj.trans i.isLt))
  have cap := Nat.mul_le_mul_right (L+1) i.isLt.le
  have size := h _ i.isLt
  have cmp (n : ℕ) : (lessConst bits w n).nodes≤w*(L+1)+2 := by
    have val := carry_nodes bits (~~~(BitVec.ofNat w n)) true w L h
    unfold lessConst; split <;> simp only [Expr.nodes] <;> omega
  constructor
  · simp only [addBit,Expr.nodes]
    nlinarith only [carry,cap,size,i.isLt]
  · simp only [inInterval,Expr.nodes]; have := cmp lo; have := cmp hi; omega
end Circuit
end HYM072
