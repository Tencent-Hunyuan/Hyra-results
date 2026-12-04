import Model

namespace HYM072

theorem admissibleChoices : (PB 0 = 0 ∧ PG 1 ≠ 0) ∧
    (∀ n : Nat, 0 < n → PB n ≤ RB n ∧ 1 ≤ RG n ∧ (4/3 : Rat) * PG n ≤ RG n) ∧
    1 / ((4/3 : Rat) * PG 1) ≤ 1 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro n hn
  simp only [PB, RB, PG, RG]
  have h : (1 : Rat) ≤ (n : Rat) := by rw [Rat.le_iff]; simp; omega
  grind

theorem validOutputHasPositiveLength (w : Bits) (h : HasSizeField w) : 0 < w.length := by
  obtain ⟨n, rest, rfl⟩ := h
  simp [unarySize] <;> omega

theorem theorem12_rawLength_impossible (f : Bits → Bits) (K : Int) : ¬ RawRequirements f K := by
  intro h
  obtain ⟨header, bound⟩ := h []
  have hpos := validOutputHasPositiveLength _ header
  have dz : (D 0)^2 = 0 := by decide +kernel
  change ((f []).length : Rat) ≤ _ * (D 0)^2 at bound
  rw [dz, Rat.mul_zero, Rat.le_iff] at bound
  simp at bound
  simp [bound] at hpos

theorem emptyGraph_lengths (k : Nat) :
    (source k).length = 20 + 2*k ∧
    (sequentialOutput k).length = (source k).length + 2^k := by
  simp [source, sequentialOutput, emptyGraph, unarySize, uintBit, denominatorField]
  omega

theorem dyadicGap_reciprocal (k : Nat) : gap k * (2 : Rat)^k = 1 := by
  have hp : 0 < (2 : Rat)^k := Rat.pow_pos (by decide)
  simp only [gap, Rat.div_def, Rat.one_mul]
  exact Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)

theorem lemma23_noRawPolynomialOutput : ¬ HasPolynomialOutput := by
  rintro ⟨C, d, bound⟩
  let t := C + d + 6
  let s := 2*t + 5
  let k := 2^s
  have ht : t+1 ≤ 2^t := Nat.lt_two_pow_self
  have hk : 1 ≤ k := Nat.one_le_two_pow
  have hbase : (source k).length+1 ≤ 2^(s+5) := by
    rw [(emptyGraph_lengths k).1, Nat.pow_add]
    change 20+2*k+1 ≤ k*32
    omega
  have hsmall : C + (s+5)*d < 2^s := by
    have hC : C ≤ t := by dsimp [t]; omega
    have hd : d ≤ t+1 := by dsimp [t]; omega
    have hsd : s+5 ≤ 10*(t+1) := by dsimp [s]; omega
    have hprod := Nat.mul_le_mul hsd hd
    have hsquare := Nat.mul_le_mul ht ht
    have hlin : C < (t+1)*(t+1) := by
      have h := Nat.mul_le_mul_left (t+1) (show 1 ≤ t+1 by omega)
      omega
    rw [Nat.mul_assoc] at hprod
    have heq : 2^s = (2^t * 2^t) * 32 := by
      change 2^(2*t+5) = _
      rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
    rw [heq]
    omega
  have hmajor : C * ((source k).length+1)^d ≤ 2^(C+(s+5)*d) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hbase d)
  have hstrict : 2^(C+(s+5)*d) < 2^k :=
    Nat.pow_lt_pow_right (by decide) hsmall
  have hb := bound k
  rw [(emptyGraph_lengths k).2] at hb
  omega

end HYM072
