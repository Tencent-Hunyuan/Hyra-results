import Formal.CountedReader

namespace HYM072
namespace CountedReader
open BitArithmetic StackProgram
variable {K : Type} [DecidableEq K]

theorem counted_state_polynomial (a : StateAllocation (Control Bool) V) (p : Program K V) (rank : A → ℕ) (one : A → Option A)
    (data : A → K → Bits) (C N : ℕ)
    (consumes : ∀ w r,one w=some r → rank r<rank w)
    (step : ∀ w,(rank w)≤N → ∃ z j,j≤C ∧ Executes p ⟨a.put clean,data w⟩ j z ∧
      match one w with | none => (a.get z.state).1=true | some r => z=⟨a.put clean,data r⟩)
    (w : A) (x : Bits) (v : Control Bool) (hN : (rank w)≤N) :
    ∃ z j,j≤((rank w)+2)*(C+16*x.length+20) ∧ Executes (read a p) ⟨a.put v,memory x (data w)⟩ j z ∧
      match skip one (value x) w with | none => z.state=a.put bad | some r => z=⟨a.put clean,memory [] (data r)⟩ := by
  sorry


theorem counted_reader_polynomial (a : StateAllocation (Control Bool) V) (p : Program K V) (one : Bits → Option Bits)
    (data : Bits → K → Bits) (C N : ℕ)
    (consumes : ∀ w r,one w=some r → r.length<w.length)
    (step : ∀ w,w.length≤N → ∃ z j,j≤C ∧ Executes p ⟨a.put clean,data w⟩ j z ∧
      match one w with | none => (a.get z.state).1=true | some r => z=⟨a.put clean,data r⟩)
    (w x : Bits) (v : Control Bool) (hN : w.length≤N) :
    ∃ z j,j≤(w.length+2)*(C+16*x.length+20) ∧ Executes (read a p) ⟨a.put v,memory x (data w)⟩ j z ∧
      match skip one (value x) w with | none => z.state=a.put bad | some r => z=⟨a.put clean,memory [] (data r)⟩ := by
  sorry


theorem binary_counted_fold (a : StateAllocation (Control Bool) V) (p : Program K V) (data : ℕ → K → Bits)
    (x : Bits) (C : ℕ) (v : Control Bool)
    (step : ∀ j,j<value x → Within p ⟨a.put clean,data j⟩ C ⟨a.put clean,data (j+1)⟩) :
    Within (read a p) ⟨a.put v,memory x (data 0)⟩
      ((value x+1)*(C+16*x.length+20)) ⟨a.put clean,memory [] (data (value x))⟩ := by
  sorry

end CountedReader
end HYM072
