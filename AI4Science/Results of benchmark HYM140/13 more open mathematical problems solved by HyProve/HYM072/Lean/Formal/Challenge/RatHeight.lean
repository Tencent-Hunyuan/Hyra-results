import Formal.RatHeight

namespace HYM072

theorem rat_height_add (a b : ℚ) : ratHeight (a+b)≤ratHeight a*ratHeight b := by
  sorry


theorem rat_height_mul (a b : ℚ) : ratHeight (a*b)≤ratHeight a*ratHeight b := by
  sorry


theorem rat_height_inv (a : ℚ) : ratHeight a⁻¹≤ratHeight a := by
  sorry


theorem offset_formula_height (q : OffsetFormula) (x : Fin 8 → ℚ) (N : ℕ) (h : ∀ i, ratHeight (x i)≤N) :
    ratHeight (q.value x)≤q.bound N := by
  sorry


theorem port_offset_expression (s : PortSettings) (e S : ℕ) (L : PortLists) :
    portOffsetFormula.value (offsetInputs s e S L)=portScalar s e S L := by
  sorry


theorem port_offset_bits (s : PortSettings) (e S : ℕ) (L : PortLists) (N : ℕ)
    (hh : ∀ i, ratHeight (offsetInputs s e S L i)≤N) :
    (fractionOf (portScalar s e S L)).bits.length ≤ 2*portOffsetFormula.bound N+7 := by
  sorry


theorem assembled_offset_bits (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (hx : s.xNum≤s.den^2+1) (hz : s.zNum≤11*s.den) (hp : s.plus≤84) (hm : s.minus≤18) :
    (fractionOf (assemblePort s k).offset).bits.length ≤
      2*portOffsetFormula.bound (offsetInputBudget (2^k))+7 := by
  sorry

end HYM072
