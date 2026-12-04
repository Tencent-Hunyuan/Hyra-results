import Formal.ThresholdMachine
import Formal.Proof.GammaWriter
import Formal.Proof.AssemblySize
import Formal.Proof.Encoding
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WordWriter
open StackProgram Polynomial Encoding Turing

theorem clear_threshold_denominators (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) :
    ∃ (D : ℕ) (P : Polynomial ℕ), 0<D ∧ ∀ n : ℕ, (↑(P.eval n):ℚ)=D*Q.eval (n:ℚ) := by
  classical
  let D := ∏ i ∈ Q.support, (Q.coeff i).den
  let P : Polynomial ℕ := Q.sum (fun i r => monomial i (r.num.toNat*(D/r.den)))
  refine ⟨D,P,Finset.prod_pos (fun i _ => (Q.coeff i).den_pos),?_⟩
  intro n
  have single (i : ℕ) (hi : i ∈ Q.support) : (↑((Q.coeff i).num.toNat*(D/(Q.coeff i).den)):ℚ)=D*Q.coeff i := by
    let r := Q.coeff i
    have divides : r.den ∣ D := Finset.dvd_prod_of_mem (fun j => (Q.coeff j).den) hi
    have mul : (↑(D/r.den):ℚ)*r.den=D := by exact_mod_cast Nat.div_mul_cancel divides
    have sign : 0≤r.num := Rat.num_nonneg.mpr (hq i)
    have num : (r.num.toNat:ℚ)=(r.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg sign
    change (↑(r.num.toNat*(D/r.den)):ℚ)=D*r
    rw [Nat.cast_mul,num,← mul]
    conv_rhs => arg 2; rw [← r.num_div_den]
    have nz : (r.den:ℚ)≠0 := by exact_mod_cast r.den_nz
    field_simp <;> ring
  unfold P
  conv_rhs => rw [as_sum_support_C_mul_X_pow Q]
  simp only [Polynomial.sum,eval_finsetSum,eval_monomial,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc,← single i hi,Nat.cast_mul]

private theorem factor_cert (P : Polynomial ℕ) (K : ℕ) :
    ∃ B : Polynomial ℕ, (∀ n, thresholdFactor P K n ≤ B.eval n) ∧
      Nonempty (Writer (fun n => unary (thresholdFactor P K n))) := by
  let L := fun n : ℕ => max 1 n
  let B : Polynomial ℕ := X+1
  have len (n : ℕ) : L n ≤ B.eval n := by simp [L,B]
  obtain ⟨length⟩ := positive_length_writer
  obtain ⟨p⟩ := polynomial_tally_writer length B len P
  let C : Polynomial ℕ := Polynomial.C (64*K)*X
  let U := C.comp B
  have count (n : ℕ) : C.eval (L n)=64*L n*K := by simp [C]; ring
  have le (n : ℕ) : 64*L n*K ≤ U.eval n := by
    rw [← count]; simpa [U,eval_comp] using nat_poly_mono C (len n)
  have cc := polynomial_tally_writer length B len C
  change Nonempty (Writer (fun n => unary (C.eval (L n)))) at cc
  simp only [count] at cc
  obtain ⟨c⟩ := cc
  obtain ⟨pow⟩ := BinaryWriter.ceil_power_converter
  obtain ⟨gam⟩ := convert_tally_writer c pow U le
  let V := P.comp B
  have pBound (n : ℕ) : P.eval (L n) ≤ V.eval n := by simpa [V,eval_comp] using nat_poly_mono P (len n)
  have product := product_tally_writer p gam V pBound
  refine ⟨V*(2*(U+1)),?_,?_⟩
  · intro n
    have power := BinaryWriter.ceil_power_growth (64*L n*K)
    have gp := le n
    change P.eval (L n)*2^(Nat.clog 2 (64*L n*K)) ≤ _
    simp only [eval_mul,eval_add,eval_ofNat,eval_one]
    exact Nat.mul_le_mul (pBound n) (by omega)
  · exact product

theorem encoded_threshold_machine (P : Polynomial ℕ) (D K : ℕ) :
    Nonempty (TM2ComputableInPolyTime unary id (thresholdBits P D K)) := by
  obtain ⟨B,size,⟨f⟩⟩ := factor_cert P K
  let A : Polynomial ℕ := 12*X+C D
  let Z : Polynomial ℕ := 16*X
  have encode (S : Polynomial ℕ) : Nonempty (Writer (fun n => uint (S.eval (thresholdFactor P K n)))) := by
    obtain ⟨s⟩ := polynomial_tally_writer f B size S
    obtain ⟨bits⟩ := binary_word_converter
    exact convert_tally_writer s bits (S.comp B) (fun n => by simpa [eval_comp] using nat_poly_mono S (size n))
  obtain ⟨a⟩ := encode A; obtain ⟨z⟩ := encode Z
  obtain ⟨az⟩ := append_word_writers a z
  obtain ⟨prefixW⟩ := constant_word_writer thresholdPrefix
  obtain ⟨w⟩ := append_word_writers prefixW az
  obtain ⟨c⟩ := writer_converter w
  change Nonempty (TM2ComputableInPolyTime unary id (fun n => thresholdPrefix ++ (uint (12*thresholdFactor P K n+D) ++ uint (16*thresholdFactor P K n))))
  simpa [A,Z,eval_add,eval_mul] using converter_polynomial_time c

theorem exact_size_threshold_algorithm (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q)
    (hq : ∀ n : ℕ, 0<n → 1≤Q.eval (n:ℚ)) (K : ℕ) :
    ∃ bits : ℕ → List Bool, Nonempty (TM2ComputableInPolyTime unary id bits) ∧
      ∀ n, decodeThresholds (bits n)=some (lengthThresholds (fun L : ℕ => Q.eval (L:ℚ)) K n) := by
  obtain ⟨D,P,hD,eq⟩ := clear_threshold_denominators Q coeff
  refine ⟨thresholdBits P D K,encoded_threshold_machine P D K,?_⟩
  intro n
  let L := max 1 n
  let t := thresholdFactor P K n
  have hd : (0:ℚ)<D := by exact_mod_cast hD
  have q := hq L (by dsimp [L]; omega)
  have pe := eq L
  have positive : 0<P.eval L := by exact_mod_cast (show (0:ℚ)<(↑(P.eval L):ℚ) by rw [pe]; positivity)
  have ht : 0<t := Nat.mul_pos positive (pow_pos (by decide) _)
  let a : Fraction := ⟨false,3,4,by decide⟩
  let c : Fraction := ⟨false,12*t+D,16*t,by omega⟩
  have bits : thresholdBits P D K n=a.bits++(c.bits++[]) := by
    simp [thresholdBits,thresholdPrefix,a,c,t,Fraction.bits,List.append_assoc]
  unfold decodeThresholds
  rw [bits,read_fraction_code]
  change (do
    let (r,rest) ← readFraction (c.bits++[])
    if rest.isEmpty then some (a.value,r.value) else none)=_
  rw [read_fraction_code]
  change some (a.value,c.value)=some (3/4,completeness (Q.eval (L:ℚ)) (2^gammaExponent L K))
  have tq : (t:ℚ)=D*Q.eval (L:ℚ)*2^gammaExponent L K := by
    change (↑(P.eval L*2^gammaExponent L K):ℚ)=_
    push_cast; rw [pe]
  congr 2
  simp only [c,Fraction.value,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,tq,completeness]
  have nz : Q.eval (L:ℚ)≠0 := by linarith
  field_simp [hd.ne',nz] <;> ring

end WordWriter
end HYM072
