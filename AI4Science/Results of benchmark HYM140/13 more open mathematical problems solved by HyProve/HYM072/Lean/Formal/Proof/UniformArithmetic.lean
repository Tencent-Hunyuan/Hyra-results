import Formal.FormulaFamily
import Formal.BoundedFamily
import Formal.PortDyadicWords
import Formal.Proof.FormulaFamily
import Formal.Proof.DigitMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format}
theorem of_nat_digits {w c : A.Val→ℕ} (W : Maps A natural w) (C : Maps A natural c) :
    Maps (A.pair natural) bit (fun z => (BitVec.ofNat (w z.1) (c z.1)).getLsbD z.2) := by
  let S := A.pair natural
  have input := first A natural; have idx := second A natural
  have fit := less idx (compose input W)
  have dig := digit_map (compose input C) idx
  have res := choose fit dig (constant S bit false)
  convert res using 1
  funext z
  rw [BitVec.getLsbD_ofNat]; by_cases h : z.2<w z.1 <;> simp [Function.comp_def,h]
theorem complement_digits {w : A.Val→ℕ} (W : Maps A natural w) (c : (x : A.Val)→BitVec (w x))
    (C : Maps (A.pair natural) bit (fun z => (c z.1).getLsbD z.2)) :
    Maps (A.pair natural) bit (fun z => (~~~(c z.1)).getLsbD z.2) := by
  let S := A.pair natural
  have fit := less (second A natural) (compose (first A natural) W)
  have res := choose fit (compose C not_bit) (constant S bit false)
  convert res using 1
  funext z; simp only [BitVec.getLsbD_not]; by_cases h : z.2<w z.1 <;> simp [h,Function.comp_def]

theorem carry_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w : A.Val→ℕ} (c : (x : A.Val)→BitVec (w x))
    (C : Maps (A.pair natural) bit (fun z => (c z.1).getLsbD z.2))
    {i : A.Val→ℕ} (I : Maps A natural i) (cap : Small A i) (cin : Bool) :
    Generated A (fun x => carryExpr (fun j => bits (x,j)) (c x) cin (i x)) := by
  let S := (A.pair natural).pair expression
  let inp := first (A.pair natural) expression
  have b := compose inp B.1; have old := second (A.pair natural) expression
  have cond := compose inp C
  have gen := choose cond (bin_map .disj b old) (bin_map .conj b old)
  let v := fun x j => carryExpr (fun k => bits (x,k)) (c x) cin j
  refine formula_recursion A i I cap v (fixed_expr A (.const cin)) _ gen ?_
    (fun z => 1+weight (bits z)) (small_add (small_const _ 1) B.2) ?_
  · intro x j _; dsimp [v,carryExpr,Function.comp_def]; by_cases h : (c x).getLsbD j=true <;> simp [h]
  · intro x j _
    simp only [v,carryExpr,weight,inputBound,Expr.nodes]; omega

theorem sum_bit_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w : A.Val→ℕ} (c : (x : A.Val)→BitVec (w x))
    (C : Maps (A.pair natural) bit (fun z => (c z.1).getLsbD z.2))
    {i : A.Val→ℕ} (I : Maps A natural i) (cap : Small A i) :
    Generated A (fun x => addBit (fun j => bits (x,j)) (c x) (i x)) := by
  have key := pair (identity A) I
  exact bin_expr .xor (compose_expr key B) (bin_expr .xor (constant_expr (compose key C)) (carry_uniform bits B c C I cap false))

theorem less_constant_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w c : A.Val→ℕ} (W : Maps A natural w) (small : Small A w) (C : Maps A natural c) :
    Generated A (fun x => lessConst (fun j => bits (x,j)) (w x) (c x)) := by
  let z := fun x => BitVec.ofNat (w x) (c x)
  have cmp := carry_uniform bits B (fun x => ~~~(z x)) (complement_digits W z (of_nat_digits W C)) W small true
  have ret := choose_expr (less C (power_map W small)) (neg_expr cmp) (fixed_expr A (.const true))
  simpa only [lessConst,decide_eq_true_eq,z] using ret

theorem interval_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w lo hi : A.Val→ℕ} (W : Maps A natural w) (small : Small A w) (L : Maps A natural lo) (H : Maps A natural hi) :
    Generated A (fun x => inInterval (fun j => bits (x,j)) (w x) (lo x) (hi x)) :=
  bin_expr .conj (neg_expr (less_constant_uniform bits B W small L)) (less_constant_uniform bits B W small H)

theorem word_compare_uniform (a b : (A.pair natural).Val→Expr ℕ) (F : Generated (A.pair natural) a) (G : Generated (A.pair natural) b)
    {w : A.Val→ℕ} (W : Maps A natural w) (small : Small A w) :
    Generated A (fun x => lessWord (fun j => a (x,j)) (fun j => b (x,j)) (w x)) := by
  let inp := first (A.pair natural) expression
  have u := compose inp F.1; have v := neg_map (compose inp G.1); have old := second (A.pair natural) expression
  have step := bin_map .disj (bin_map .conj u v) (bin_map .conj (bin_map .xor u v) old)
  let acc := fun x j => pairCarry (fun k => a (x,k)) (fun k => b (x,k)) j
  apply neg_expr
  apply formula_recursion A w W small acc (fixed_expr A (.const true)) _ step (fun _ _ _ => rfl)
    (fun z => 8+2*(weight (a z)+weight (b z)))
    (small_add (small_const _ 8) (small_mul (small_const _ 2) (small_add F.2 G.2)))
  intro x j _
  simp only [acc,pairCarry,weight,Expr.nodes,inputBound]; omega
end HYM072.PortableFormula
