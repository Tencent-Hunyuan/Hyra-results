import Formal.IsingEnergy

namespace HYM072
open Matrix WithLp
open scoped Kronecker ComplexOrder
variable {W I : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I] [DecidableEq I] [Nonempty I]

theorem row_energy_upper (A B : Matrix W W ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian) (δ : ℝ)
    (rows : ∀ x, (∑ y,‖(A-B) x y‖)≤δ) : matrixGround A-δ≤matrixGround B := by
  sorry


theorem conditional_ground_energy (T : Matrix W W ℂ) (hT : T.IsHermitian) (F : W→Matrix I I ℂ)
    (e : W→ℝ) (v : W→I→ℝ) (unit : ∀ x,‖toLp 2 (v x)‖=1)
    (floor : ∀ x,(F x-e x • 1).PosSemidef)
    (ev : ∀ x,F x *ᵥ (fun i => (v x i:ℂ))=(e x:ℂ) • (fun i => (v x i:ℂ)))
    (ε K : ℝ) (hε : 0≤ε) (near : ∀ x y,|1-inner ℝ (toLp 2 (v x)) (toLp 2 (v y))|≤ε)
    (bound : ∀ x,(∑ y,‖T x y‖)≤K) :
    let G := T ⊗ₖ (1 : Matrix I I ℂ)+workFibres F
    let A := T+diagonal (fun x => (e x:ℂ))
    matrixGround A≤matrixGround G ∧ matrixGround G≤matrixGround A+K*ε := by
  sorry

end HYM072
