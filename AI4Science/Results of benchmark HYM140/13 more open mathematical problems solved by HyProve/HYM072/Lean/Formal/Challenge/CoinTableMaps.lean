import Formal.CoinTableMaps

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A B : Format}

theorem table_pull {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
    (acc : TableAccess A R T) {p : B.Val→A.Val} (P : Maps B A p) :
    TableAccess B (fun x => R (p x)) (fun x => T (p x)) := by
  sorry


theorem table_start {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
    (acc : TableAccess A R T) (a b : Fin 4) : Maps A natural (fun x => (T x).start a b) := by
  sorry


theorem relabel_carry (f : ι→κ) (b : ℕ→Expr ι) (c : BitVec w) (cin : Bool) (i : ℕ) :
    (carryExpr b c cin i).relabel f=carryExpr (fun j => (b j).relabel f) c cin i := by
  sorry


theorem relabel_add_bit (f : ι→κ) (b : ℕ→Expr ι) (c : BitVec w) (i : ℕ) :
    (addBit b c i).relabel f=addBit (fun j => (b j).relabel f) c i := by
  sorry


theorem relabel_interval (f : ι→κ) (b : ℕ→Expr ι) (w l h : ℕ) :
    (inInterval b w l h).relabel f=inInterval (fun j => (b j).relabel f) w l h := by
  sorry


theorem relabel_select (f : ι→κ) (p a b : Expr ι) :
    (selectExpr p a b).relabel f=selectExpr (p.relabel f) (a.relabel f) (b.relabel f) := by
  sorry


theorem relabel_less_word (f : ι→κ) (a b : ℕ→Expr ι) (w : ℕ) :
    (lessWord a b w).relabel f=lessWord (fun j => (a j).relabel f) (fun j => (b j).relabel f) w := by
  sorry


theorem coin_wire_expr {R j : A.Val→ℕ} (P : Maps A natural R) (cap : Small A R) (J : Maps A natural j) :
    Generated A (fun x => (coinBitExpr (R x) (j x)).relabel Fin.val) := by
  sorry


theorem row_wire_expr {R j : A.Val→ℕ} (P : Maps A natural R) (cap : Small A R) (J : Maps A natural j) :
    Generated A (fun x => (rowBitExpr (R x) (j x)).relabel Fin.val) := by
  sorry


theorem old_wire_expr {R j : A.Val→ℕ} (P : Maps A natural R) (cap : Small A R) (J : Maps A natural j) :
    Generated A (fun x => (CoinTable.oldBit (R x) (j x)).relabel Fin.val) := by
  sorry


theorem row_condition_expr {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
    (access : TableAccess A R T) (k : Fin 4×Fin 4) :
    Generated A (fun x => ((T x).rowCondition k).relabel Fin.val) := by
  sorry

end HYM072.PortableFormula
