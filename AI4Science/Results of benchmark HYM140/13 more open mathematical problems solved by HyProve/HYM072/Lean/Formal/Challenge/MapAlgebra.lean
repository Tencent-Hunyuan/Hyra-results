import Formal.BooleanMaps
import Formal.ListAccess

namespace HYM072.PolynomialMaps
variable {S A B : Format}

theorem left_map {f : S.Val→(A.pair B).Val} (F : Maps S (A.pair B) f) : Maps S A (fun x => (f x).1) := by
  sorry


theorem right_map {f : S.Val→(A.pair B).Val} (F : Maps S (A.pair B) f) : Maps S B (fun x => (f x).2) := by
  sorry


theorem add_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x+g x) := by
  sorry


theorem sub_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x-g x) := by
  sorry


theorem mul_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x*g x) := by
  sorry


theorem div_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x/g x) := by
  sorry


theorem mod_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S natural (fun x => f x%g x) := by
  sorry


theorem eq_map {f g : S.Val→ℕ} (F : Maps S natural f) (G : Maps S natural g) : Maps S bit (fun x => decide (f x=g x)) := by
  sorry


theorem singleton_map {f : S.Val→A.Val} (F : Maps S A f) :
    Maps S (sequence A) (fun x => [f x]) := by
  sorry


theorem append_lists {f g : S.Val→List A.Val} (F : Maps S (sequence A) f) (G : Maps S (sequence A) g) :
    Maps S (sequence A) (fun x => f x++g x) := by
  sorry


theorem item_map {f : S.Val→List A.Val} {g : S.Val→ℕ} (default : A.Val) (F : Maps S (sequence A) f) (G : Maps S natural g) :
    Maps S A (fun x => ((f x).drop (g x)).headD default) := by
  sorry


theorem map_list (A B C : Format) (f : (A.pair B).Val→C.Val) (d : B.Val) (F : Maps (A.pair B) C f) :
    Maps (A.pair (sequence B)) (sequence C) (fun p => p.2.map (fun b => f (p.1,b))) := by
  sorry


theorem list_range (S A : Format) (f : (S.pair natural).Val→A.Val) (F : Maps (S.pair natural) A f)
    (n : S.Val→ℕ) (N : Maps S natural n) (P : Polynomial ℕ) (bound : ∀ x,n x≤P.eval (S.bits x).length) :
    Maps S (sequence A) (fun x => (List.range (n x)).map (fun j => f (x,j))) := by
  sorry

end HYM072.PolynomialMaps
