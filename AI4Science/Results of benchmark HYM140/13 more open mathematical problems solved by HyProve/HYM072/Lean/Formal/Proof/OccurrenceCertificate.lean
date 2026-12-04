import Formal.OccurrenceCertificate
import Formal.Proof.RawGraphSize
import Mathlib.Tactic
namespace HYM072
open Polynomial Encoding

theorem nonnegative_eval_mono (R : ℚ[X]) (h : nonnegativeCoeffs R) :
    Monotone (fun n : ℕ => R.eval (n:ℚ)) := by
  intro a b ab
  change R.eval (a:ℚ)≤R.eval (b:ℚ)
  rw [eval_eq_sum_range,eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ab) i) (h i)

theorem occurrence_polynomial_coefficients (R : ℚ[X]) (hr : nonnegativeCoeffs R) :
    nonnegativeCoeffs (scalePolynomial R) ∧ nonnegativeCoeffs (targetPolynomial R) := by
  have c (q : ℚ) (h : 0≤q) : nonnegativeCoeffs (C q) := by intro i; simp [coeff_C]; split <;> simp_all
  have add {p q : ℚ[X]} (a : nonnegativeCoeffs p) (b : nonnegativeCoeffs q) : nonnegativeCoeffs (p+q) := by
    intro i; rw [coeff_add]; exact add_nonneg (a _) (b _)
  have mul {p q : ℚ[X]} (a : nonnegativeCoeffs p) (b : nonnegativeCoeffs q) : nonnegativeCoeffs (p*q) := by
    intro i; rw [coeff_mul]; exact Finset.sum_nonneg fun z _ => mul_nonneg (a _) (b _)
  have one : nonnegativeCoeffs 1 := by simpa using c 1 (by norm_num)
  have x : nonnegativeCoeffs X := by intro i; simp only [coeff_X]; split <;> norm_num
  have pow {p : ℚ[X]} (a : nonnegativeCoeffs p) (k : ℕ) : nonnegativeCoeffs (p^k) := by
    induction k with
    | zero => simpa using one
    | succ i ih => rw [pow_succ]; exact mul ih a
  have A : nonnegativeCoeffs (scalePolynomial R) := mul (mul (c _ (by positivity)) (pow x 30)) (pow (add one hr) 9)
  exact ⟨A,mul (mul (c _ (by norm_num)) A) hr⟩

theorem target_polynomial_value (R : ℚ[X]) (n : ℕ) :
    (targetPolynomial R).eval (n:ℚ)=occurrenceTarget (fun j => R.eval (j:ℚ)) n := by
  simp [targetPolynomial,scalePolynomial,occurrenceTarget,scaleDominator]

theorem occurrence_wire_certificate (R : ℚ[X]) (coeff : nonnegativeCoeffs R)
    (positive : ∀ n : ℕ, 0<n → 1≤R.eval (n:ℚ)) (w : Bits) :
    let f := fun j : ℕ => R.eval (j:ℚ)
    let out := rawOccurrenceGraph f w
    let Q := targetPolynomial R
    out.length≤(occurrenceWirePoly (naturalMajorant R)).eval w.length ∧
    ∃ y, graphField.decode out=some y ∧ legalGraph y ∧ 1/Q.eval (out.length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, occField.decode w=some z → legalOcc z → 1/f w.length≤z.2.2.2.2.value-z.2.2.2.1.value →
        y=simulateWire w.length z ∧ (occurrenceEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤occurrenceEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  let f := fun j : ℕ => R.eval (j:ℚ)
  let out := rawOccurrenceGraph f w
  have mono := nonnegative_eval_mono R coeff
  have qc := (occurrence_polynomial_coefficients R coeff).2
  obtain ⟨y,read,leg,gap,correct⟩ := raw_occurrence_reduction f mono positive w
  have sz := graph_size_fields out y read
  have nn : ∀ p : ℚ[X], nonnegativeCoeffs p → ∀ n : ℕ, 0≤p.eval (n:ℚ) := by
    intro p hp n; rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (by positivity)
  have ypos : 0<y.1 := by
    cases pass : checkedOccurrence f w with
    | none =>
      have eq : y = (2,[],fractionOf 0,fractionOf 1) := by
        rw [rawOccurrenceGraph,occurrence_guard_fallback _ _ _ pass,decode_written graph_codec] at read
        exact (Option.some.inj read).symm
      simp [eq]
    | some z =>
      obtain ⟨rz,lz,gz⟩ := (occurrence_precheck_iff _ _ _).mp pass
      have nonzero := (occurrence_wire_counts w z rz).1
      have gp := (div_le_iff₀ (zero_lt_one.trans_le (positive _ nonzero))).mpr (show 1≤(z.2.2.2.2.value-z.2.2.2.1.value)*f w.length from gz)
      have eq := (correct z rz lz gp).1
      rw [eq]
      change 0 < _+w.length
      omega
  have qpos : 0<(targetPolynomial R).eval (y.1:ℚ) := by
    rw [target_polynomial_value]; unfold occurrenceTarget scaleDominator
    have rp := positive y.1 ypos
    have rn : 0<R.eval (y.1:ℚ) := zero_lt_one.trans_le rp
    have yn : 0<(y.1:ℚ) := by exact_mod_cast ypos
    positivity
  refine ⟨raw_graph_polynomial_size R positive mono w,y,read,leg,?_,correct⟩
  apply (one_div_le_one_div_of_le qpos (nonnegative_eval_mono _ qc sz.2.1)).trans
  simpa [target_polynomial_value,f] using gap
end HYM072
