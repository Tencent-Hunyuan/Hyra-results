import Formal.SelectorWriter
import Formal.Proof.BankLayoutMaps
import Formal.Proof.MuxWriter
import Formal.Proof.LocalProgramMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format} {n R l M : A.Val→ℕ}

theorem selector_test_generated (layout : BankLayout A n R l) {i : A.Val→ℕ} (I : Maps A natural i) :
    Generated A (fun x => (inInterval (bankTestBit (n x) (R x) (l x)) (l x) (i x) (i x+1)).relabel address) := by
  let S := A.pair natural
  have x := first A natural; have j := second A natural
  have lay := layout_pull layout x
  have idx := min_map j lay.selectors
  have cap := small_dom lay.smallSelectors (A:=S) (f:=fun z => min z.2 (l z.1)) (fun z => Nat.min_le_right ..)
  have inp := input_expr (add_map (add_map lay.witness lay.coins) idx) (small_add (small_add lay.smallWitness lay.smallCoins) cap)
  have raw := choose_expr (less j lay.selectors) inp (fixed_expr S (.const false))
  have bits : Generated S (fun z => (bankTestBit (n z.1) (R z.1) (l z.1) z.2).relabel address) := by
    convert raw using 1
    funext z
    by_cases h : z.2<l z.1
    · simp [bankTestBit,h,Expr.relabel,Function.comp_def,(bank_addresses (n z.1) (R z.1) (l z.1)).2.2.1,min_eq_left h.le]
    · simp [bankTestBit,h,Expr.relabel,Function.comp_def]
  simpa only [relabel_interval] using interval_uniform _ bits layout.selectors layout.smallSelectors I (add_map I (constant A natural 1))

theorem bank_formula_generated (lay : BankLayout A n R l) (count : Maps A natural M) (cap : Small A M) (pos : ∀ x,0<M x)
    {C I : (x : A.Val)→CoinTable (2^(R x))} (CC : TableAccess A R C) (II : TableAccess A R I)
    (es : (x : A.Val)→Fin (M x)→WitnessPair (Fin (n x)))
    (u : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).first.val))
    (v : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).second.val))
    (j : (x : A.Val)→BankWire (n x) (R x) (l x)) (J : Maps A natural (fun x => address (j x))) :
    Generated A (fun x => (bankFormula (es x) (es x (edgeIndex pos x 0)) (C x) (I x) (l x) (j x)).relabel address) := by
  let S := A.pair natural
  have orig := first A natural
  have idx := second A natural
  have L := layout_pull lay orig
  have p := selector_test_generated L idx
  let ed := fun z : S.Val => es z.1 (edgeIndex pos z.1 z.2)
  have br := branch_wire_generated L (table_pull CC orig) ed u v (fun z => j z.1) (compose orig J)
  have k := pair (identity A) (constant A natural 0)
  have u0 := compose k u; have v0 := compose k v
  have idle := branch_wire_generated lay II (fun x => es x (edgeIndex pos x 0)) u0 v0 j J
  have result := mux_generated count cap p br idle
  convert result using 1
  funext x
  let F := fun i acc => selectExpr ((inInterval (bankTestBit (n x) (R x) (l x)) (l x) i (i+1)).relabel address)
    ((branchWire (es x (edgeIndex pos x i)) (C x) (j x)).relabel address) acc
  have idxs : (List.finRange (M x)).map Fin.val=List.range (M x) := by apply List.ext_getElem <;> simp
  let b := branchWire (es x (edgeIndex pos x 0)) (I x) (j x)
  have fold (xs : List (Fin (M x))) :
      (xs.foldr (fun i acc => selectExpr (inInterval (bankTestBit (n x) (R x) (l x)) (l x) i.val (i.val+1))
        (branchWire (es x i) (C x) (j x)) acc) b).relabel address=(xs.map Fin.val).foldr F (b.relabel address) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.foldr_cons,List.map_cons,relabel_select,ih,F,edgeIndex,Nat.mod_eq_of_lt i.isLt]
  exact (fold _).trans (by rw [idxs]; rfl)

theorem selector_code_writer (lay : BankLayout A n R l) (count : Maps A natural M) (cap : Small A M) (pos : ∀ x,0<M x)
    {C I : (x : A.Val)→CoinTable (2^(R x))} (CC : TableAccess A R C) (II : TableAccess A R I)
    (es : (x : A.Val)→Fin (M x)→WitnessPair (Fin (n x)))
    (u : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).first.val))
    (v : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).second.val)) :
    Maps A verifierFormat (fun x => selectorCode (es x) (es x (edgeIndex pos x 0)) (C x) (I x) (l x)) := by
  let width := fun x => n x+(R x+(l x+1))
  have W := add_map lay.witness (add_map lay.coins (add_map lay.selectors (constant A natural 1)))
  have sz := small_add lay.smallWitness (small_add lay.smallCoins (small_add lay.smallSelectors (small_const A 1)))
  let S := A.pair natural
  have orig := first A natural
  let j := fun z : S.Val => (bankNumbering (n z.1) (R z.1) (l z.1)).symm (⟨z.2%width z.1,Nat.mod_lt _ (by dsimp [width]; omega)⟩)
  have J : Maps S natural (fun z => address (j z)) := by
    simpa only [address,j,Equiv.apply_symm_apply,width,Function.comp_def] using mod_map (second A natural) (compose orig W)
  have key := pair (compose (first S natural) orig) (second S natural)
  have pull := layout_pull lay orig
  have count' := compose orig count
  have cap' := small_comp orig cap
  have pos' := fun z : S.Val => pos z.1
  have code := bank_formula_generated pull count' cap' pos' (table_pull CC orig) (table_pull II orig) (fun z => es z.1)
    (compose key u) (compose key v) j J
  apply verifier_writer lay.witness lay.coins lay.selectors
  apply inplace_map A width W sz _ _ code.1
  intro x i
  simp [bankProgram,j,width,Nat.mod_eq_of_lt i.isLt,twice_relabel,address,Function.comp_def] <;> rfl
end HYM072.PortableFormula
