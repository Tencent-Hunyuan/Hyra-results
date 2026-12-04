import Formal.SignedIsing

namespace HYM072
open Matrix WithLp
open scoped Kronecker ComplexOrder

theorem signed_ising_energy {n m : ℕ} (T : QMatrix n) (herm : T.IsHermitian) (f : Fin m→ℝ)
    (positive : ∀ i,0≤f i) (d : ℝ) (hd : 1≤d) (u v : Fin m→Fin n) (K : ℝ)
    (bound : ∀ x,(∑ y,‖T x y‖)≤K) :
    let E := matrixGround (isingLogical T f u v)
    let H := matrixGround (isingPhysical T f d u v)
    let k := (∑ i,f i*d^2)
    E-k≤H ∧ H≤E-k+K*(m*(2/(d^2+1))) := by
  sorry


theorem signed_ising_thresholds {n m : ℕ} (T : QMatrix n) (herm : T.IsHermitian) (f : Fin m→ℚ)
    (pos : ∀ i,0≤f i) (u v : Fin m→Fin n) (K a b : ℚ) (nn : 0≤K) (ab : a<b)
    (bound : ∀ x,(∑ y,‖T x y‖)≤(K:ℝ)) :
    let d := signedScale m K (b-a)
    let k := ∑ i,f i*d^2
    let E := matrixGround (isingLogical T (fun i => (f i:ℝ)) u v)
    let H := matrixGround (isingPhysical T (fun i => (f i:ℝ)) d u v)
    (∀ i,0 ≤ isingCoupling (f i) d ∧ 0 ≤ isingField (f i) d) ∧
    |H-(E-(k:ℝ))|≤((b-a:ℚ):ℝ)/4 ∧
    (E≤a → H≤((a-k+(b-a)/4:ℚ):ℝ)) ∧ ((b:ℝ)≤E → ((b-k-(b-a)/4:ℚ):ℝ)≤H) ∧
    (b-k-(b-a)/4)-(a-k+(b-a)/4)=(b-a)/2 := by
  sorry

end HYM072
