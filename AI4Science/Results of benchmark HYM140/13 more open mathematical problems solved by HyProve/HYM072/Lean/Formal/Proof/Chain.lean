import Formal.Chain
import Mathlib.Tactic
namespace HYM072

theorem physical_chain_fibres (L : ℝ) (p r : Bool) (i j : Fin 4) :
    rawFibre L (bitValue p) (bitValue r) i j =
    (chainEdges p r i j : ℝ) - (if i=j then L*((1-2*bitValue (cBit i))+(1-2*bitValue (dBit i))) else 0) := by
  cases p <;> cases r <;> fin_cases i <;> fin_cases j <;>
    norm_num [rawFibre, chainEdges, hStar, bitValue, oneOn, cBit, dBit, pairIndex, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ] <;> ring

theorem chain_field_range (L : ℝ) (hL : 100 ≤ L) :
    0 < etaU L ∧ etaU L < 2 ∧ 0 < etaV L ∧ etaV L < 2 := by
  have h : 0 < L := by linarith
  have h2 : 100*L ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) h.le]
  have h3 : 100*L^2 ≤ L^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L)]
  unfold etaU etaV
  constructor <;> try constructor
  all_goals try constructor
  all_goals field_simp
  all_goals nlinarith

end HYM072
