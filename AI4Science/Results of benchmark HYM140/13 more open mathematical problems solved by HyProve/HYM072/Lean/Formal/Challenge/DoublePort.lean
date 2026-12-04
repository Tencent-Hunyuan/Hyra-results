import Formal.DoublePort

namespace HYM072
open Matrix
open scoped Kronecker
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem switch_port_field (M t : ℝ) (Y : Matrix (Bool × E) (Bool × E) ℂ) (A : Matrix Bool Bool ℂ) :
    (portWithMediator E false M t Y).submatrix swapTwo swapTwo + A ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ) =
    (portWithMediator E false M t (Y+A ⊗ₖ (1 : Matrix E E ℂ))).submatrix swapTwo swapTwo := by
  sorry


theorem double_port_energy (M tx tz : ℝ) (pos : 0<M)
    (sx : 40≤2*M*(1+tx^2)) (sz : 40≤2*M*(1+tz^2))
    (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    let A := mediatorCompression true tz + mediatorCompression false tx
    let target := -M*(1+tx^2)-M*(1+tz^2)+matrixGround (Y+A ⊗ₖ (1 : Matrix E E ℂ))
    0 ≤ target-matrixGround (doublePort M tx tz Y) ∧
      target-matrixGround (doublePort M tx tz Y) ≤ 100/(M*(1+tx^2))+100/(M*(1+tz^2)) := by
  sorry


theorem calibrated_compressions (s : PortSettings) :
    let x : ℝ := s.xNum/s.den
    let z : ℝ := s.zNum/s.den
    integerAxial s+mediatorCompression true z+mediatorCompression false x =
      s.effective + (axialOffset z+transverseOffset x) • 1 := by
  sorry

end HYM072
