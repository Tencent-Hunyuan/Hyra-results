import Formal.TransverseSystem

namespace HYM072
open Matrix WithLp
open scoped Kronecker ComplexOrder

theorem pin_embedding_isometry (n m : ℕ) : (pinEmbedding n m)ᴴ * pinEmbedding n m = 1 := by
  sorry


theorem pin_work_compression {n m : ℕ} (D : QMatrix n) :
    (pinEmbedding n m)ᴴ * (D ⊗ₖ (1 : QMatrix m)) * pinEmbedding n m = D := by
  sorry


theorem pin_sector_compression {n m : ℕ} (F : Config n → QMatrix m) :
    (pinEmbedding n m)ᴴ * sectors F * pinEmbedding n m = diagonal (fun x => expectPin m (F x)) := by
  sorry


theorem transverse_system_compression {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℝ) (W : ℝ) :
    (pinEmbedding n m)ᴴ * (transverseOutput D u h W + (5/4*W*m : ℝ) • 1) * pinEmbedding n m =
      transverseInput D u h := by
  sorry


theorem transverse_system_energy {n m : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin m → Fin n) (h : Fin m → ℝ) (W δ : ℝ) (hd : 0<δ)
    (hn : ∀ i, 0 ≤ h i) (budget : ∀ i, (4/5)^2*(5/4*h i)^2/δ+(6/5)*(5/4*h i) ≤ 2*(5/4)*W) :
    let shift := 5/4*W*m
    matrixGround (transverseInput D u h)-shift-m*δ ≤ matrixGround (transverseOutput D u h W) ∧
      matrixGround (transverseOutput D u h W) ≤ matrixGround (transverseInput D u h)-shift := by
  sorry


theorem transverse_rational_reduction {n m : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin m → Fin n) (h : Fin m → ℚ) (a b B : ℚ) (hab : a<b) (hm : 0<m)
    (hn : ∀ i, 0≤h i) (bound : ∀ i, 5/4*h i ≤ B) :
    let ε := (b-a)/8
    let W := commonPinWeight m B ε
    let shift : ℚ := 5/4*W*m
    let E := matrixGround (transverseInput D u (fun i => (h i:ℝ)))
    let E' := matrixGround (transverseOutput D u (fun i => (h i:ℝ)) W)
    let a' := a+ε-shift
    let b' := b-ε-shift
    |E'-(E-shift)| ≤ (ε:ℝ) ∧ (E ≤ a → E' ≤ a') ∧ ((b:ℝ) ≤ E → (b':ℝ) ≤ E') ∧
      b'-a'=3/4*(b-a) := by
  sorry


theorem transverse_no_fields {n : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin 0 → Fin n) (h : Fin 0 → ℝ) (W : ℝ) :
    matrixGround (transverseOutput D u h W) = matrixGround (transverseInput D u h) := by
  sorry


theorem transverse_both_branches {n m : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin m → Fin n) (h : Fin m → ℚ) (a b B : ℚ) (hab : a<b)
    (hn : ∀ i, 0≤h i) (bound : ∀ i, 5/4*h i ≤ B) :
    let W := commonPinWeight m B ((b-a)/8)
    let bounds := transverseThresholds m a b W
    let E := matrixGround (transverseInput D u (fun i => (h i:ℝ)))
    let E' := transverseResultEnergy D u h W
    let shift : ℚ := 5/4*W*m
    |E'-(E-shift)| ≤ (((b-a)/8:ℚ):ℝ) ∧
      (E ≤ a → E' ≤ bounds.1) ∧ ((b:ℝ) ≤ E → (bounds.2:ℝ) ≤ E') ∧
      3/4*(b-a) ≤ bounds.2-bounds.1 ∧
      (m=0 → bounds = (a,b) ∧ E'=E) ∧ (0<m → bounds.2-bounds.1=3/4*(b-a)) := by
  sorry

end HYM072
