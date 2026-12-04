import Formal.IsingMediator

namespace HYM072
open Matrix
open scoped ComplexOrder

theorem ising_fibre_floor (f d : ℝ) (hf : 0≤f) (hd : 1≤d) (a b : Bool) :
    let t := isingSign a b
    (isingFibre f d t-isingFloor f d t • 1).PosSemidef ∧
    isingFibre f d t *ᵥ (fun x => (isingAmplitude d t x:ℂ)) =
      (isingFloor f d t:ℂ) • (fun x => (isingAmplitude d t x:ℂ)) ∧
    isingFloor f d t= -(f*d^2)-f*spinSign a*spinSign b := by
  sorry


theorem ising_amplitude_overlap (d t u : ℝ) (hd : 1≤d) (ht : |t|≤1) (hu : |u|≤1) :
    let inner := ∑ b : Bool, isingAmplitude d t b*isingAmplitude d u b
    (d^2-1)/(d^2+1) ≤ inner ∧ inner≤1 ∧ (t=u → inner=1) := by
  sorry

end HYM072
