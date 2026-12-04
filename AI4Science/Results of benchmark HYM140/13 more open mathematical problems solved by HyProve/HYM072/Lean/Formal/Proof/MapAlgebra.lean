import Formal.BooleanMaps
import Formal.ListAccess
import Formal.Proof.BooleanMaps
import Formal.Proof.ListAccess
import Mathlib.Tactic
namespace HYM072.PolynomialMaps
variable {S A B : Format}
theorem left_map {f : S.Val→(A.pair B).Val} (F : Maps S (A.pair B) f) : Maps S A (fun x => (f x).1) :=
  compose F (first A B)
theorem right_map {f : S.Val→(A.pair B).Val} (F : Maps S (A.pair B) f) : Maps S B (fun x => (f x).2) :=
  compose F (second A B)
theorem add_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x+g x) :=
  apply_operation .add F G
theorem sub_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x-g x) :=
  apply_operation .sub F G
theorem mul_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x*g x) :=
  apply_operation .mul F G
theorem div_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x/g x) :=
  apply_operation .div F G
theorem mod_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x%g x) :=
  apply_operation .mod F G
theorem eq_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S bit (fun x => decide (f x=g x)) := by
  have neg := compose (less G F) not_bit
  have branch := choose (less F G) (constant S bit false) neg
  convert branch using 1
  funext x
  rcases lt_trichotomy (f x) (g x) with h|h|h
  · simp [Function.comp_def,h,h.ne]
  · simp [Function.comp_def,h]
  · simp [Function.comp_def,h,h.ne',not_lt_of_ge h.le]
theorem singleton_map {f : S.Val→A.Val} (F : Maps S A f) :
    Maps S (sequence A) (fun x => [f x]) := compose (pair F (constant S (sequence A) [])) (list_cons A)
theorem append_lists {f g : S.Val→List A.Val} (F : Maps S (sequence A) f) (G : Maps S (sequence A) g) :
    Maps S (sequence A) (fun x => f x++g x) := compose (pair F G) (list_append A)
theorem item_map {f : S.Val→List A.Val} {g : S.Val→ℕ} (default : A.Val) (F : Maps S (sequence A) f) (G : Maps S natural g) :
    Maps S A (fun x => ((f x).drop (g x)).headD default) := compose (pair F G) (list_item A default)

theorem map_list (A B C : Format) (f : (A.pair B).Val→C.Val) (d : B.Val) (F : Maps (A.pair B) C f) :
    Maps (A.pair (sequence B)) (sequence C) (fun p => p.2.map (fun b => f (p.1,b))) := by
  have each := as_bits (singleton_map F)
  have run := list_flat_writer A B _ d each
  apply read_bits
  convert run using 1
  funext p
  change packList C (p.2.map _) = p.2.flatMap (fun b => packList C [f (p.1,b)])
  obtain ⟨x,l⟩ := p
  induction l with
  | nil => rfl
  | cons b l ih => simp [packList,FramedMachine.frame,List.append_assoc] at ih ⊢; exact ih

theorem list_range (S A : Format) (f : (S.pair natural).Val→A.Val) (F : Maps (S.pair natural) A f)
    (n : S.Val→ℕ) (N : Maps S natural n) (P : Polynomial ℕ) (bound : ∀ x,n x≤P.eval (S.bits x).length) :
    Maps S (sequence A) (fun x => (List.range (n x)).map (fun j => f (x,j))) := by
  have run := range_writer S _ (as_bits (singleton_map F)) _ N P bound
  apply read_bits
  convert run using 1
  funext x
  change packList A ((List.range (n x)).map _)=ranges _ (n x)
  generalize n x=k
  induction k with
  | zero => rfl
  | succ k ih => simp [List.range_succ,List.map_append,pack_append,ranges] at ih ⊢; exact ih
end HYM072.PolynomialMaps
