import Formal.LoopClock

namespace HYM072.PolynomialMaps
open Polynomial Encoding RegisterAction BitArithmetic Turing

theorem binary_loop_clock {Z : Type} (n : Z→ℕ) (x : Z→Bits) (P : ℕ[X])
    (bound : ∀ z,n z≤P.eval (uint (n z)++x z).length) :
    ∃ g : Bits→Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ z,g (uint (n z)++x z)=unarySize (n z)++x z := by
  sorry


theorem reencode {A B : Format} {f : A.Val→B.Val} (same : ∀ x,A.bits x=B.bits (f x)) : Maps A B f := by
  sorry


theorem as_bits {A B : Format} {f : A.Val→B.Val} (F : Maps A B f) :
    Maps A raw (fun x => B.bits (f x)) := by
  sorry


theorem read_bits {A B : Format} {f : A.Val→B.Val} (F : Maps A raw (fun x => B.bits (f x))) : Maps A B f := by
  sorry


theorem append_maps {A : Format} {f g : A.Val→Bits} (F : Maps A raw f) (G : Maps A raw g) :
    Maps A raw (fun x => f x++g x) := by
  sorry


theorem indexed_iteration (A : Format) (f : A.Val→A.Val) (F : Maps A A f) (k : A.Val→ℕ) (K : Maps A natural k)
    (P Q : ℕ[X]) (count : ∀ x,k x≤P.eval (A.bits x).length)
    (width : ∀ x i,i≤k x → (A.bits (f^[i] x)).length≤Q.eval (A.bits x).length) :
    Maps A A (fun x => f^[k x+1] x) := by
  sorry

end HYM072.PolynomialMaps
