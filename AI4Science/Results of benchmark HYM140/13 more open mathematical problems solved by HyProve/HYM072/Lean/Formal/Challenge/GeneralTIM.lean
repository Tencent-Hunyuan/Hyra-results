import Formal.GeneralTIM

namespace HYM072
open Matrix Encoding
open scoped Kronecker

theorem gauge_field_sum {n : ℕ} (t : Fin n→ℚ) :
    ((gaugeFields t).map (fun z => (z.1:ℝ) • negativeX z.2)).sum=
      ∑ i, -((|t i|:ℚ):ℝ) • pauliX i := by
  sorry


theorem bond_sum {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) :
    (timListing J t).diagonalPart=∑ u,∑ v, if u<v then (J u v:ℝ) • localZZ u v else 0 := by
  sorry


theorem tim_herm {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) :
    (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))).IsHermitian := by
  sorry


theorem tim_listing_gauge {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) :
    (∀ z∈(timListing J t).fields,0≤z.1) ∧
    matrixGround ((timListing J t).matrixWith negativeX)=
      matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))) := by
  sorry


theorem rational_anchored_coordinates {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) :
    reindex (anchorSplit n) (anchorSplit n)
      (timEven (fun i j => (anchorJ J g i j:ℝ)) (fun i => (anchorT t i:ℝ)))=
      anchoredTIM (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ)) (fun i => (g i:ℝ)) := by
  sorry


theorem general_TIM_to_weighted {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let z := generalTIMToWeighted J t g a b
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    weightedField.decode (weightedField.write z)=some z ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value ∧
    (∀ q u,(q,u)∈z.2.1 → u<z.1 ∧ 0≤q.value) ∧
    ∀ q u v,(q,(u,v))∈z.2.2.1 → u<z.1 ∧ v<z.1 ∧ u≠v ∧ 0≤q.value := by
  sorry

end HYM072
