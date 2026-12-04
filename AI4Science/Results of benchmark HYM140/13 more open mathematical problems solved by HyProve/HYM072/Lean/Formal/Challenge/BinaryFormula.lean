import Formal.BinaryFormula

namespace HYM072
namespace Circuit

theorem carry_formula (bits : ℕ→Expr ι) (c x : BitVec w) (cin : Bool) (env : ι→Bool) (i : ℕ)
    (inputs : ∀ j < i, (bits j).eval env=x.getLsbD j) :
    (carryExpr bits c cin i).eval env=BitVec.carry i x c cin := by
  sorry


theorem constant_adder_formula (bits : ℕ→Expr ι) (c x : BitVec w) (env : ι→Bool) (i : Fin w)
    (inputs : ∀ j<w, (bits j).eval env=x.getLsbD j) :
    (addBit bits c i).eval env=(x+c).getLsbD i := by
  sorry


theorem compare_constant_formula (bits : ℕ→Expr ι) (x : BitVec w) (c : ℕ) (env : ι→Bool)
    (inputs : ∀ j<w, (bits j).eval env=x.getLsbD j) :
    (lessConst bits w c).eval env=decide (x.toNat<c) := by
  sorry


theorem interval_formula (bits : ℕ→Expr ι) (x : BitVec w) (lo hi : ℕ) (env : ι→Bool)
    (inputs : ∀ j<w, (bits j).eval env=x.getLsbD j) :
    (inInterval bits w lo hi).eval env=decide (lo≤x.toNat ∧ x.toNat<hi) := by
  sorry


theorem carry_nodes (bits : ℕ→Expr ι) (c : BitVec w) (cin : Bool) (i L : ℕ)
    (h : ∀ j < i, (bits j).nodes≤L) : (carryExpr bits c cin i).nodes≤1+i*(L+1) := by
  sorry


theorem arithmetic_formula_sizes (bits : ℕ→Expr ι) (c : BitVec w) (lo hi L : ℕ) (i : Fin w)
    (h : ∀ j<w, (bits j).nodes≤L) :
    (addBit bits c i).nodes≤(w+2)*(L+4) ∧
    (inInterval bits w lo hi).nodes≤2*(w*(L+1)+3)+2 := by
  sorry

end Circuit
end HYM072
