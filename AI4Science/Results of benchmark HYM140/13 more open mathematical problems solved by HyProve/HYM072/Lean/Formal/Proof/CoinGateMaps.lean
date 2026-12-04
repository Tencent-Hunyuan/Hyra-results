import Formal.CoinTableMaps
import Formal.Proof.CoinTableMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format} {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))}
theorem moved_wire_expr (access : TableAccess A R T) (k : Fin 4×Fin 4)
    {j : A.Val→ℕ} (J : Maps A natural j) :
    Generated A (fun x => ((T x).movedBit k (j x)).relabel Fin.val) := by
  have P := access.precision
  have cap := access.bound
  let i := fun x => min (j x) (R x)
  have I : Maps A natural i := min_map J P
  have bound : Small A i := small_dom cap (fun _ => Nat.min_le_right ..)
  have low := table_start access k.1 k.2; have high := table_start access k.2 k.1
  have ac := access.entry k.1 k.2
  have pull := table_pull access (first A natural)
  have coin := coin_wire_expr pull.precision pull.bound (second A natural)
  have other := constant_expr (digit_map (constant A natural k.2.val) (sub_map J P))
  by_cases same : k.1=k.2
  · let z := fun x => BitVec.ofNat (R x) (2*(T x).start k.1 k.2+(T x).count k.1 k.2)
    have num := add_map (mul_map (constant A natural 2) low) ac
    have sum := sum_bit_uniform _ (neg_expr coin) z (of_nat_digits P num) I bound
    have result := choose_expr (less J P) sum other
    convert result using 1
    funext x
    by_cases h : j x<R x
    · simp [CoinTable.movedBit,same,h,relabel_add_bit,Expr.relabel,z,i,Nat.min_eq_left h.le,Function.comp_def]
    · simp [CoinTable.movedBit,h,Expr.relabel]
  · let z := fun x => BitVec.ofNat (R x) (2^(R x)+(T x).start k.2 k.1-(T x).start k.1 k.2)
    have num := sub_map (add_map (power_map P cap) high) low
    have sum := sum_bit_uniform _ coin z (of_nat_digits P num) I bound
    have result := choose_expr (less J P) sum other
    convert result using 1
    funext x
    by_cases h : j x<R x
    · simp [CoinTable.movedBit,same,h,relabel_add_bit,z,i,Nat.min_eq_left h.le,Function.comp_def]
    · simp [CoinTable.movedBit,h,Expr.relabel]

theorem partner_wire_expr (access : TableAccess A R T) {j : A.Val→ℕ} (J : Maps A natural j) :
    Generated A (fun x => ((T x).partnerBit (j x)).relabel Fin.val) := by
  let fold := fun (ks : List (Fin 4×Fin 4)) x => ks.foldr
    (fun k prev => selectExpr ((T x).rowCondition k) ((T x).movedBit k (j x)) prev) (CoinTable.oldBit (R x) (j x))
  have go (ks) : Generated A (fun x => (fold ks x).relabel Fin.val) := by
    induction ks with
    | nil => exact old_wire_expr access.precision access.bound J
    | cons k ks ih => exact select_expr (row_condition_expr access k) (moved_wire_expr access k J) ih
  exact go CoinTable.pairs

theorem gate_control_expr (access : TableAccess A R T) :
    Generated A (fun x => (T x).gateControl.relabel Fin.val) := by
  have pull := table_pull access (first A natural)
  have j := second A natural
  have a := old_wire_expr pull.precision pull.bound j
  have b := partner_wire_expr pull j
  have out := add_map access.precision (constant A natural 2)
  have cap := small_add access.bound (small_const A 2)
  have f := word_compare_uniform _ _ a b out cap
  have g := word_compare_uniform _ _ b a out cap
  simpa only [CoinTable.gateControl,relabel_select,Expr.relabel,outputWire,relabel_less_word,
    Function.comp_apply] using select_expr (input_expr out cap) f g

theorem coin_gate_bit_map (access : TableAccess A R T) (j : (x : A.Val)→Fin (R x+3))
    (J : Maps A natural (fun x => (j x).val)) :
    Generated A (fun x => ((T x).gateBit (j x)).relabel Fin.val) := by
  have bound : Small A (fun x => (j x).val) := small_dom (small_add access.bound (small_const A 3)) (fun x => (j x).isLt.le)
  have orig := input_expr J bound
  have c := gate_control_expr access
  have m := partner_wire_expr access J
  have test := less J (add_map access.precision (constant A natural 2))
  have result := choose_expr test (select_expr c m orig) (bin_expr .xor orig c)
  convert result using 1
  funext x
  by_cases h : (j x).val<R x+2 <;> simp [CoinTable.gateBit,h,Expr.relabel,relabel_select]
end HYM072.PortableFormula
