import Formal.FramedMachine

namespace HYM072.FramedMachine
open Turing
open MachineCleanup (Run)
open Polynomial
variable (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool)

theorem frame_output (p x y : Bits) (m : ℕ)
    (h : TM2OutputsInTime t (x.map a.symm) (some (y.map b.symm)) m) :
    Nonempty (TM2OutputsInTime (machine t a b) ((frame p x).map a.symm) (some ((frame p y).map b.symm)) (m+2*p.length+3)) := by
  sorry


theorem framed_polynomial_time {A B : Type} (input : A→Bits) (output : B→Bits) (f : A→B)
    (F : TM2ComputableInPolyTime input output f) :
    Nonempty (TM2ComputableInPolyTime (fun z : Bits×A => frame z.1 (input z.2))
      (fun z : Bits×B => frame z.1 (output z.2)) (fun z => (z.1,f z.2))) := by
  sorry

end HYM072.FramedMachine
