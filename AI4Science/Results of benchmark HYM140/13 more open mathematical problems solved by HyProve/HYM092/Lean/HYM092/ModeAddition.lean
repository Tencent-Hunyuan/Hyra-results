module

public import HYM092.ModeData
public import Mathlib.Tactic.Ring

/-! Linearity of the mode equations and inequalities for adding a Green
correction to the finite trigonometric seed. -/

public section
namespace HYM092.Cylinder

theorem diagTerm_add (t n a a' a'' b b' b'' : ℝ) :
    diagTerm t n (a+b) (a'+b') (a''+b'') =
      diagTerm t n a a' a'' + diagTerm t n b b' b'' := by
  unfold diagTerm
  ring

theorem downTerm_add (t n a a' b b' : ℝ) :
    downTerm t n (a+b) (a'+b') = downTerm t n a a' + downTerm t n b b' := by
  unfold downTerm
  ring

theorem upTerm_add (t n a a' b b' : ℝ) :
    upTerm t n (a+b) (a'+b') = upTerm t n a a' + upTerm t n b b' := by
  unfold upTerm
  ring

theorem combine_low_bounds {t a a' b b' A B : ℝ} (ht : 0 ≤ t)
    (ha : t*(|a-1|+|a'|) ≤ A) (hb : t*(|b|+|b'|) ≤ B) :
    t*(|a+b-1|+|a'+b'|) ≤ A+B := by
  calc
    _ ≤ t*((|a-1|+|b|)+(|a'|+|b'|)) := by
      rw [show a+b-1 = (a-1)+b by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add (abs_add_le ..) (abs_add_le ..)) ht
    _ = t*(|a-1|+|a'|)+t*(|b|+|b'|) := by ring
    _ ≤ A+B := add_le_add ha hb

theorem combine_high_bounds {t n a a' a'' b b' b'' A B : ℝ} (ht : 0 ≤ t) (hn : 0 ≤ n)
    (ha : t*(n^2*|a|+n*|a'|+|a''|) ≤ A) (hb : t*(n^2*|b|+n*|b'|+|b''|) ≤ B) :
    t*(n^2*|a+b|+n*|a'+b'|+|a''+b''|) ≤ A+B := by
  calc
    _ ≤ t*(n^2*(|a|+|b|)+n*(|a'|+|b'|)+(|a''|+|b''|)) := by
      apply mul_le_mul_of_nonneg_left _ ht
      apply add_le_add _ (abs_add_le ..)
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le ..) (sq_nonneg n))
        (mul_le_mul_of_nonneg_left (abs_add_le ..) hn)
    _ = t*(n^2*|a|+n*|a'|+|a''|) + t*(n^2*|b|+n*|b'|+|b''|) := by ring
    _ ≤ A+B := add_le_add ha hb

end HYM092.Cylinder
