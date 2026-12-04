import Formal.PortableFormula
import Formal.BooleanMaps
import Formal.ListAccess
import Formal.BoundedFamily
import Formal.Proof.ExpressionMaps
import Formal.Proof.BoundedFamily
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps Polynomial

theorem reverse_map (A : Format) (d : A.Val) : Maps (sequence A) (sequence A) List.reverse := by
  let S := sequence A
  have xs := first S natural
  have j := second S natural
  have n := list_length A
  have idx := sub_map (sub_map (compose xs n) (constant (S.pair natural) natural 1)) j
  have read := item_map d xs idx
  have bound (x : List A.Val) : x.length≤(X:ℕ[X]).eval (S.bits x).length := by simpa using item_count_bound A x
  have run := list_range S A _ read _ n X bound
  convert run using 1
  funext x
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i<x.length := by simpa using hi
    have small : x.length-1-i<x.length := by omega
    simp [List.getElem_reverse,List.headD_eq_head?_getD,List.head?_drop,h,small,Function.comp_def]

theorem append_range {A B : Format} {f : (A.pair natural).Val→List B.Val} (F : Maps (A.pair natural) (sequence B) f)
    {n : A.Val→ℕ} (N : Maps A natural n) (cap : Small A n) :
    Maps A (sequence B) (fun x => (List.range (n x)).flatMap (fun i => f (x,i))) := by
  obtain ⟨P,p⟩ := cap
  have run := range_writer A _ (as_bits F) n N P p
  apply read_bits
  convert run using 1
  funext x
  change packList B ((List.range (n x)).flatMap _) = ranges _ (n x)
  generalize n x=k
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ,pack_append,ranges] at ih ⊢; exact ih

theorem oracle_map {A : Format} {e : A.Val→Expr ℕ} {s t out : A.Val→ℕ}
    (E : Maps A expression e) (S : Maps A natural s) (T : Maps A natural t) (O : Maps A natural out) :
    Maps A (sequence gate) (fun x => (e x).xorInto (fun i => s x+i) (t x) (out x)) := by
  have code := compile_map E S T
  exact append_lists (append_lists code (singleton_map (controlled_map T O))) (compose code (reverse_map gate (.flip 0)))

theorem relabel_compiled (e : Expr ι) (f : ι→κ) (g : κ→ℕ) (t : ℕ) : (e.relabel f).compile g t=e.compile (g ∘ f) t := by
  induction e generalizing t with
  | const | input => rfl
  | neg a ih => simp [Expr.relabel,Expr.compile,ih]
  | bin op a b ha hb => simp [Expr.relabel,Expr.compile,ha,hb,(relabel_formula _ _ (fun _ => false)).2]

private theorem flatten_fin (n : ℕ) (f : ℕ→List α) (g : Fin n→List α) (eq : ∀ i,f i.val=g i) :
    (List.range n).flatMap f=(List.finRange n).flatMap g := by
  have val : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem <;> simp
  rw [←val,List.flatMap_map]
  exact List.flatMap_congr fun i _ => eq i

theorem inplace_map (A : Format) (n : A.Val→ℕ) (N : Maps A natural n) (size : Small A n)
    (F : (x : A.Val)→Fin (n x)→Expr (Fin (n x))) (e : (A.pair natural).Val→Expr ℕ)
    (E : Maps (A.pair natural) expression e) (spec : ∀ x (i : Fin (n x)),e (x,i.val)=((F x i).relabel Fin.val)) :
    Maps A (sequence gate) (fun x => inPlace (F x)) := by
  let S := A.pair natural
  have base := first A natural
  have w := compose base N
  have j := second A natural
  have dst := add_map w j
  have scratch := mul_map (constant S natural 2) w
  have a := append_range (oracle_map E (constant S natural 0) scratch dst) N size
  have b := append_range (oracle_map E w scratch j) N size
  have left := controlled_map j dst
  have right := controlled_map dst j
  have swaps := append_range (append_lists (append_lists (singleton_map left) (singleton_map right)) (singleton_map left)) N size
  have all := append_lists (append_lists a b) swaps
  convert all using 1
  funext x
  unfold inPlace wordOracle
  dsimp only [Function.comp_apply]
  symm
  apply congrArg₂ List.append
  all_goals first | apply flatten_fin | apply congrArg₂ List.append <;> apply flatten_fin
  all_goals
    intro i
    simp [Expr.xorInto,spec,relabel_compiled,Function.comp_def,swapPair]

end HYM072.PortableFormula
