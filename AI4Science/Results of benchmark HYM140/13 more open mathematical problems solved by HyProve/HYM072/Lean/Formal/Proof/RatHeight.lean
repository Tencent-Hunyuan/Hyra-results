import Formal.RatHeight
import Formal.Proof.ExpansionSize
import Formal.Proof.PortResources
import Mathlib.Tactic
namespace HYM072

theorem rat_height_add (a b : ℚ) : ratHeight (a+b)≤ratHeight a*ratHeight b := by
  unfold ratHeight
  rw [Rat.num_add,Rat.den_add]
  apply (Nat.add_le_add (Int.natAbs_ediv_le_natAbs ..) (Nat.div_le_self ..)).trans
  have h := Int.natAbs_add_le (a.num*(b.den:ℤ)) (b.num*(a.den:ℤ))
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  nlinarith only [h,Nat.zero_le (a.num.natAbs*b.num.natAbs)]

theorem rat_height_mul (a b : ℚ) : ratHeight (a*b)≤ratHeight a*ratHeight b := by
  unfold ratHeight
  rw [Rat.num_mul,Rat.den_mul]
  apply (Nat.add_le_add (Int.natAbs_ediv_le_natAbs ..) (Nat.div_le_self ..)).trans
  rw [Int.natAbs_mul]
  nlinarith only [Nat.zero_le (a.num.natAbs*b.den),Nat.zero_le (a.den*b.num.natAbs)]

theorem rat_height_inv (a : ℚ) : ratHeight a⁻¹≤ratHeight a := by
  by_cases az : a=0
  · simp [az]
  have nz : a.num ≠ 0 := by simpa using az
  have sgn : a.num.sign.natAbs=1 := by
    rcases lt_or_gt_of_ne nz with neg|pos
    · simp [Int.sign_eq_neg_one_of_neg neg]
    · simp [Int.sign_eq_one_of_pos pos]
  simp [ratHeight,Rat.num_inv,Rat.den_inv,Int.natAbs_mul,sgn,nz,Nat.add_comm]

theorem offset_formula_height (q : OffsetFormula) (x : Fin 8 → ℚ) (N : ℕ) (h : ∀ i, ratHeight (x i)≤N) :
    ratHeight (q.value x)≤q.bound N := by
  induction q with
  | input i => exact h i
  | const n => simp [ratHeight,OffsetFormula.value,OffsetFormula.bound]
  | neg a ih => simpa [ratHeight,OffsetFormula.value,OffsetFormula.bound] using ih
  | inv a ih => exact (rat_height_inv _).trans ih
  | add a b ha hb => exact (rat_height_add _ _).trans (Nat.mul_le_mul ha hb)
  | mul a b ha hb => exact (rat_height_mul _ _).trans (Nat.mul_le_mul ha hb)

theorem port_offset_expression (s : PortSettings) (e S : ℕ) (L : PortLists) :
    portOffsetFormula.value (offsetInputs s e S L)=portScalar s e S L := by
  simp [portOffsetFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,OffsetFormula.sq,
    offsetInputs,portScalar,transverseR,div_eq_mul_inv,pow_two,sub_eq_add_neg]

theorem port_offset_bits (s : PortSettings) (e S : ℕ) (L : PortLists) (N : ℕ)
    (hh : ∀ i, ratHeight (offsetInputs s e S L i)≤N) :
    (fractionOf (portScalar s e S L)).bits.length ≤ 2*portOffsetFormula.bound N+7 := by
  let q := portScalar s e S L
  have b := offset_formula_height portOffsetFormula _ N hh
  rw [port_offset_expression] at b
  have n := crude_uint_size q.num.natAbs
  have d := crude_uint_size q.den
  change (fractionOf q).bits.length≤_
  simp only [fractionOf,Encoding.Fraction.bits,List.length_append,List.length_cons,List.length_nil]
  change q.num.natAbs+q.den≤_ at b
  omega
theorem assembled_offset_bits (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (hx : s.xNum≤s.den^2+1) (hz : s.zNum≤11*s.den) (hp : s.plus≤84) (hm : s.minus≤18) :
    (fractionOf (assemblePort s k).offset).bits.length ≤
      2*portOffsetFormula.bound (offsetInputBudget (2^k))+7 := by
  let b : ℕ := 2^k
  let e : ℕ := 2^(k+7)
  let L := portLists s e
  let S := portGraphScale L (1/(2:ℚ)^k)
  have dd : s.den=512*b := by rw [den,pow_add]; dsimp [b]; ring
  have ee : e=128*b := by dsimp [e,b]; rw [pow_add]; ring
  have total : L.transverse.length+L.positive.length+L.negative.length≤portListBudget b :=
    port_lists_budget s k den hx hz hp hm
  have counts := assembled_port_counts s k
  have limit := (calibrated_port_graph_size s k den hx hz hp hm).2
  rw [counts.2] at limit
  change pinEdgeCount S L.transverse.length L.positive.length L.negative.length+_+2≤portEdgeBudget b at limit
  change (fractionOf (portScalar s e S L)).bits.length≤_
  apply port_offset_bits
  intro i
  rw [dd] at hx hz
  have castH (n : ℕ) : ratHeight (n:ℚ)=n+1 := by simp [ratHeight]
  change ratHeight (offsetInputs s e S L i) ≤ 1+512*b+((512*b)^2+1)+11*(512*b)+128*b+portEdgeBudget b+portListBudget b
  fin_cases i <;> simp [offsetInputs,castH,-Nat.cast_mul] <;> omega

end HYM072
