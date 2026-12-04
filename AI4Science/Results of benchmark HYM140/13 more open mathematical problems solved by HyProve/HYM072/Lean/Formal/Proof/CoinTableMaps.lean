import Formal.CoinTableMaps
import Formal.Proof.UniformArithmetic
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A B : Format}
theorem table_pull {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
    (acc : TableAccess A R T) {p : B.Val→A.Val} (P : Maps B A p) :
    TableAccess B (fun x => R (p x)) (fun x => T (p x)) :=
  ⟨compose P acc.precision,small_comp P acc.bound,fun a b => compose P (acc.entry a b)⟩

theorem table_start {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
    (acc : TableAccess A R T) (a b : Fin 4) : Maps A natural (fun x => (T x).start a b) := by
  let m := fun (j : Fin b.val) x => (T x).count a (Fin.castLE b.isLt.le j)
  have sum (s : Finset (Fin b.val)) : Maps A natural (fun x => ∑ j∈s,m j x) := by
    induction s using Finset.induction_on with
    | empty => simpa using constant A natural 0
    | insert j s h ih =>
      have add := add_map (acc.entry a (Fin.castLE b.isLt.le j)) ih
      simpa [Finset.sum_insert h,m] using add
  exact sum Finset.univ

theorem relabel_carry (f : ι→κ) (b : ℕ→Expr ι) (c : BitVec w) (cin : Bool) (i : ℕ) :
    (carryExpr b c cin i).relabel f=carryExpr (fun j => (b j).relabel f) c cin i := by
  induction i <;> simp [carryExpr,Expr.relabel, *]
theorem relabel_add_bit (f : ι→κ) (b : ℕ→Expr ι) (c : BitVec w) (i : ℕ) :
    (addBit b c i).relabel f=addBit (fun j => (b j).relabel f) c i := by simp [addBit,Expr.relabel,relabel_carry]
theorem relabel_interval (f : ι→κ) (b : ℕ→Expr ι) (w l h : ℕ) :
    (inInterval b w l h).relabel f=inInterval (fun j => (b j).relabel f) w l h := by
  simp only [inInterval,lessConst,Expr.relabel]
  split_ifs <;> simp [Expr.relabel,relabel_carry]
theorem relabel_select (f : ι→κ) (p a b : Expr ι) :
    (selectExpr p a b).relabel f=selectExpr (p.relabel f) (a.relabel f) (b.relabel f) := rfl
theorem relabel_less_word (f : ι→κ) (a b : ℕ→Expr ι) (w : ℕ) :
    (lessWord a b w).relabel f=lessWord (fun j => (a j).relabel f) (fun j => (b j).relabel f) w := by
  have eq (i : ℕ) : (pairCarry a b i).relabel f=pairCarry (fun j => (a j).relabel f) (fun j => (b j).relabel f) i := by
    induction i <;> simp [pairCarry,Expr.relabel, *]
  simp [lessWord,Expr.relabel,eq]

theorem coin_wire_expr {R j : A.Val→ℕ} (P : Maps A natural R) (cap : Small A R) (J : Maps A natural j) :
    Generated A (fun x => (coinBitExpr (R x) (j x)).relabel Fin.val) := by
  let k := fun x => min (j x) (R x)
  have K : Small A k := small_dom cap (fun _ => Nat.min_le_right ..)
  have ret := choose_expr (less J P) (input_expr (min_map J P) K) (fixed_expr A (.const false))
  convert ret using 1
  funext x; by_cases h : j x<R x
  · simp [coinBitExpr,coinWire,Expr.relabel,h,k,Nat.min_eq_left h.le]
  · simp [coinBitExpr,h,Expr.relabel]
theorem row_wire_expr {R j : A.Val→ℕ} (P : Maps A natural R) (cap : Small A R) (J : Maps A natural j) :
    Generated A (fun x => (rowBitExpr (R x) (j x)).relabel Fin.val) := by
  have K := min_map J (constant A natural 2)
  have kb : Small A (fun x => min (j x) 2) := small_dom (small_const A 2) (fun _ => Nat.min_le_right ..)
  have ret := choose_expr (less J (constant A natural 2)) (input_expr (add_map P K) (small_add cap kb)) (fixed_expr A (.const false))
  convert ret using 1
  funext x; by_cases h : j x<2
  · simp [rowBitExpr,rowWire,Expr.relabel,h,Nat.min_eq_left h.le]
  · simp [rowBitExpr,h,Expr.relabel]
theorem old_wire_expr {R j : A.Val→ℕ} (P : Maps A natural R) (cap : Small A R) (J : Maps A natural j) :
    Generated A (fun x => (CoinTable.oldBit (R x) (j x)).relabel Fin.val) := by
  have ret := choose_expr (less J P) (coin_wire_expr P cap J) (row_wire_expr P cap (sub_map J P))
  convert ret using 1
  funext x; by_cases h : j x<R x <;> simp [CoinTable.oldBit,h]

theorem row_condition_expr {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
    (access : TableAccess A R T) (k : Fin 4×Fin 4) :
    Generated A (fun x => ((T x).rowCondition k).relabel Fin.val) := by
  have pull := table_pull access (first A natural)
  have j := second A natural
  have row := row_wire_expr pull.precision pull.bound j
  have coin := coin_wire_expr pull.precision pull.bound j
  have lo := table_start access k.1 k.2
  have hi := add_map lo (access.entry k.1 k.2)
  have left := interval_uniform _ row (constant A natural 2) (small_const A 2) (constant A natural k.1.val) (constant A natural (k.1.val+1))
  have right := interval_uniform _ coin access.precision access.bound lo hi
  simpa only [CoinTable.rowCondition,Expr.relabel,relabel_interval,Function.comp_apply] using bin_expr .conj left right
end HYM072.PortableFormula
