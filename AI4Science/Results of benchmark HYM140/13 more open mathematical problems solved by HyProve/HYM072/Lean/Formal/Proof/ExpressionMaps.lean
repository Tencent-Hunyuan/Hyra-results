import Formal.ExpressionMaps
import Formal.Proof.GateMaps
import Formal.Proof.ReversibleCircuit
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {S : Format}
theorem formula_parts {e : S.Val→Expr ℕ} (E : Maps S expression e) :
    Maps S natural (fun x => (e x).nodes) ∧ Maps S (sequence gate) (fun x => portable (e x)) := by
  have encode : Maps expression (natural.pair (sequence gate)) (fun e => (e.nodes,portable e)) := reencode (A:=expression) (B:=natural.pair (sequence gate)) (f:=fun e => (e.nodes,portable e)) (fun _ => rfl)
  exact ⟨left_map (compose E encode),right_map (compose E encode)⟩
theorem from_parts {e : S.Val→Expr ℕ} (N : Maps S natural (fun x => (e x).nodes))
    (G : Maps S (sequence gate) (fun x => portable (e x))) : Maps S expression e := by
  have bytes := as_bits (pair N G)
  exact read_bits bytes
theorem input_map {u : S.Val→ℕ} (U : Maps S natural u) : Maps S expression (fun x => .input (u x)) := by
  apply from_parts (constant S natural 1)
  exact singleton_map (controlled_map (mul_map (constant S natural 2) U) (constant S natural 1))
theorem constant_map {u : S.Val→Bool} (U : Maps S bit u) : Maps S expression (fun x => .const (u x)) := by
  have mk := choose U (constant S expression (.const true)) (constant S expression (.const false))
  convert mk using 1
  funext x; cases u x <;> rfl

theorem neg_map {e : S.Val→Expr ℕ} (E : Maps S expression e) : Maps S expression (fun x => .neg (e x)) := by
  obtain ⟨N,G⟩ := formula_parts E
  apply from_parts (add_map (constant S natural 1) N)
  simp only [unary_fragment]
  exact append_lists (shifted_gates (constant S natural 1) G) (constant S (sequence gate) [.controlled 3 1,.flip 1])
theorem bin_map (op : BinOp) {e f : S.Val→Expr ℕ} (E : Maps S expression e) (F : Maps S expression f) :
    Maps S expression (fun x => .bin op (e x) (f x)) := by
  obtain ⟨N,G⟩ := formula_parts E
  obtain ⟨M,H⟩ := formula_parts F
  have off := add_map (constant S natural 1) N
  apply from_parts (add_map off M)
  simp only [binary_fragment]
  exact append_lists (append_lists (shifted_gates (constant S natural 1) G) (shifted_gates off H))
    (gate_sequence op (constant S natural 3) (add_map (mul_map (constant S natural 2) off) (constant S natural 1)) (constant S natural 1))
theorem select_map {p a b : S.Val→Expr ℕ} (P : Maps S expression p) (A : Maps S expression a) (B : Maps S expression b) :
    Maps S expression (fun x => selectExpr (p x) (a x) (b x)) :=
  bin_map .disj (bin_map .conj P A) (bin_map .conj (neg_map P) B)
theorem compile_map {e : S.Val→Expr ℕ} {s t : S.Val→ℕ} (E : Maps S expression e)
    (input : Maps S natural s) (scratch : Maps S natural t) :
    Maps S (sequence gate) (fun x => (e x).compile (fun i => s x+i) (t x)) := by
  have gs := compose (pair (pair input scratch) (formula_parts E).2) (renumbered_gates (natural.pair natural) _ placed_map)
  convert gs using 1
  funext x; exact (placed_fragment (e x) (s x) (t x)).symm

private theorem address_bounds (e : Expr ℕ) (t : ℕ) :
    ∀ g∈compileAt (fun i => 2*i) (fun j => 2*j+1) t e, ∀ i,g.Uses i→i≤2*(inputBound e+t+e.nodes)+1 := by
  induction e generalizing t with
  | const b =>
    cases b <;> simp [compileAt,inputBound,Expr.nodes,Gate.Uses] <;> omega
  | input j => simp [compileAt,inputBound,Expr.nodes,Gate.Uses]; omega
  | neg a ih =>
    intro g h i u
    simp only [compileAt,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|rfl|rfl
    · have := ih (t+1) g h i u; simp [inputBound,Expr.nodes]; omega
    all_goals simp [Gate.Uses] at u; simp [inputBound,Expr.nodes]; omega
  | bin op a b ha hb =>
    intro g h i u
    simp only [compileAt,List.mem_append] at h
    have left := Nat.le_max_left (inputBound a) (inputBound b)
    have right := Nat.le_max_right (inputBound a) (inputBound b)
    simp only [inputBound,Expr.nodes]
    rcases h with (h|h)|h
    · have := ha (t+1) g h i u; omega
    · have := hb (t+1+a.nodes) g h i u; omega
    · cases op <;> simp [BinOp.gates] at h <;> rcases h with rfl|rfl|rfl <;> simp [Gate.Uses] at u <;> omega

theorem expression_encoding_bound (e : Expr ℕ) : (expression.bits e).length≤
    16*(e.nodes+1)+3*e.nodes*(32*(2*(inputBound e+e.nodes)+3)+16) := by
  let m := 2*(inputBound e+e.nodes)+1
  have bound (g : Gate) (h : g∈portable e) (i) (u : g.Uses i) : i≤m := by
    simpa only [Nat.add_zero,m] using address_bounds e 0 g h i u
  have size (g) (h : g∈portable e) : (gate.bits g).length≤16*(m+2)+7 := by
    have addr (i) (u : g.Uses i) : (Encoding.uint i).length≤2*(m+1)+1 :=
      (crude_uint_size i).trans (by have := bound g h i u; omega)
    have tag (k : ℕ) (small : k≤2) : (Encoding.uint k).length≤7 := (crude_uint_size k).trans (by omega)
    cases g <;> simp only [gate,quad,Format.pair,Gate.record,natural,frame_length]
    all_goals first
      | rename_i t; have := addr t (by simp [Gate.Uses]); have := tag 0 (by decide); omega
      | rename_i a t; have := addr t (by simp [Gate.Uses]); have := addr a (by simp [Gate.Uses]); have := tag 0 (by decide); have := tag 1 (by decide); omega
      | rename_i a b t; have := addr t (by simp [Gate.Uses]); have := addr a (by simp [Gate.Uses]); have := addr b (by simp [Gate.Uses]); have := tag 2 (by decide); omega
  have each (gs : List Gate) (hs : ∀ g∈gs,(gate.bits g).length≤16*(m+2)+7) :
      (packList gate gs).length≤gs.length*(32*(m+2)+16) := by
    induction gs with
    | nil => simp [packList]
    | cons g gs ih =>
      have h := hs g List.mem_cons_self; have tail := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
      simp only [packList,frame_length,List.length_cons]
      rw [Nat.add_one_mul gs.length]; omega
  have packed := each _ size
  have len : (portable e).length≤3*e.nodes := by
    have h := congrArg List.length (placed_fragment e 0 0)
    simp only [List.length_map] at h
    exact h.trans_le (compiled_length ..)
  have total := packed.trans (Nat.mul_le_mul_right _ len)
  change (FramedMachine.frame (Encoding.uint e.nodes) (packList gate (portable e))).length≤_
  rw [frame_length]; have n := crude_uint_size e.nodes
  change _≤3*e.nodes*(32*(2*(inputBound e+e.nodes)+3)+16) at total
  omega
end HYM072.PortableFormula
