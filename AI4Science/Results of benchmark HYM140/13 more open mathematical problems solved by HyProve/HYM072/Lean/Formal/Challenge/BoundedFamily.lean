import Formal.BoundedFamily

namespace HYM072.PolynomialMaps
open Polynomial
open FramedMachine (frame)
variable {A B : Format}

theorem small_const (A : Format) (n : ℕ) : Small A (fun _ => n) := by
  sorry


theorem small_dom {f g : A.Val→ℕ} (G : Small A g) (h : ∀ x,f x≤g x) : Small A f := by
  sorry


theorem small_add {f g : A.Val→ℕ} (F : Small A f) (G : Small A g) : Small A (fun x => f x+g x) := by
  sorry


theorem small_mul {f g : A.Val→ℕ} (F : Small A f) (G : Small A g) : Small A (fun x => f x*g x) := by
  sorry


theorem small_bits {f : A.Val→B.Val} (F : Maps A B f) : Small A (fun x => (B.bits (f x)).length) := by
  sorry


theorem small_comp {f : A.Val→B.Val} {g : B.Val→ℕ} (F : Maps A B f) (G : Small B g) : Small A (fun x => g (f x)) := by
  sorry


theorem bounded_indices {f : (A.pair natural).Val→ℕ} {n : A.Val→ℕ} (F : Small (A.pair natural) f) (N : Small A n) :
    ∃ D : ℕ[X],∀ x j,j≤n x→f (x,j)≤D.eval (A.bits x).length := by
  sorry


theorem family_recursion (A B : Format) (n : A.Val→ℕ) (N : Maps A natural n) (small : Small A n)
    (v : A.Val→ℕ→B.Val) (base : Maps A B (fun x => v x 0))
    (f : ((A.pair natural).pair B).Val→B.Val) (F : Maps ((A.pair natural).pair B) B f)
    (next : ∀ x i,i≤n x → f ((x,i),v x i)=v x (i+1))
    (width : ∃ D : ℕ[X],∀ x i,i≤n x→(B.bits (v x i)).length≤D.eval (A.bits x).length) :
    Maps A B (fun x => v x (n x)) := by
  sorry

end HYM072.PolynomialMaps
