import Formal.RangeWriter

namespace HYM072.PolynomialMaps
open Turing Polynomial Encoding
open FramedMachine (frame)

theorem frame_length (x y : Bits) : (frame x y).length=2*x.length+1+y.length := by
  sorry


theorem map_output_length {A B : Format} {f : A.Val→B.Val} (F : Maps A B f) :
    ∃ P : ℕ[X],∀ x,(B.bits (f x)).length≤P.eval (A.bits x).length := by
  sorry


theorem initial_iteration (Z A : Format) (s : Z.Val→ℕ→A.Val) (init : Maps Z A (fun x => s x 0))
    (k : Z.Val→ℕ) (K : Maps Z natural k) (f : A.Val→A.Val) (F : Maps A A f)
    (next : ∀ x i,i≤k x→f (s x i)=s x (i+1)) (P Q : ℕ[X])
    (pad : ∀ x,(Z.bits x).length≤(A.bits (s x 0)).length)
    (count : ∀ x,k x≤P.eval (Z.bits x).length)
    (width : ∀ x i,i≤k x→(A.bits (s x i)).length≤Q.eval (Z.bits x).length) :
    Maps Z A (fun x => s x (k x+1)) := by
  sorry


theorem range_writer (A : Format) (row : (A.pair natural).Val→Bits) (F : Maps (A.pair natural) raw row)
    (n : A.Val→ℕ) (N : Maps A natural n) (P : ℕ[X]) (count : ∀ x,n x≤P.eval (A.bits x).length) :
    Maps A raw (fun x => ranges (fun j => row (x,j)) (n x)) := by
  sorry

end HYM072.PolynomialMaps
