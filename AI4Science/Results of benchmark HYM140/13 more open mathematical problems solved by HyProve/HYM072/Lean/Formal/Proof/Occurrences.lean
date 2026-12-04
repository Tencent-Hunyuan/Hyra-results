import Formal.Occurrences
import Formal.Proof.Pauli
import Formal.Proof.Rounding
namespace HYM072
open scoped Matrix.Norms.L2Operator

theorem term_norm_le {n : ℕ} (t : Term n) : ‖t.matrix‖ ≤ 5/4 := by
  cases t with
  | a u => exact (a_norm u).le
  | zz u v h => dsimp [Term.matrix]; rw [zz_norm]; norm_num

theorem occurrence_rounding_norm {n : ℕ} (s : ℕ) (xs : List (ℚ × Term n))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) :
    ‖occMatrix (expandTerms s xs) - s • weightedMatrix xs‖ ≤ 5/8 * xs.length := by
  induction xs with
  | nil => simp [occMatrix, expandTerms, weightedMatrix]
  | cons p xs ih =>
    obtain ⟨w,t⟩ := p
    have hnum : |(repeats s w : ℝ) - s*(w : ℝ)| ≤ 1/2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr (repetition_error s w (hw _ List.mem_cons_self))
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    have hnorm : ‖((repeats s w : ℂ) - s*(w : ℂ)) • t.matrix‖ ≤ 5/8 := by
      rw [norm_smul]
      have eqNorm : ‖(repeats s w : ℂ) - s*(w : ℂ)‖ = |(repeats s w : ℝ) - s*(w : ℝ)| := by
        have h : Complex.ofReal ((repeats s w : ℝ) - s*(w : ℝ)) = (repeats s w : ℂ) - s*(w : ℂ) := by push_cast; rfl
        rw [← h, Complex.norm_real, Real.norm_eq_abs]
      rw [eqNorm]
      calc
        _ ≤ (1/2 : ℝ) * (5/4) := mul_le_mul hnum (term_norm_le t) (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    have heq : occMatrix (expandTerms s ((w,t)::xs)) - s • weightedMatrix ((w,t)::xs) =
        ((repeats s w : ℂ) - s*(w : ℂ)) • t.matrix +
        (occMatrix (expandTerms s xs) - s • weightedMatrix xs) := by
      simp [occMatrix, weightedMatrix, expandTerms, nsmul_add, List.map_replicate,
        sub_smul, mul_smul, Nat.cast_smul_eq_nsmul]
      abel
    rw [heq]
    apply (norm_add_le ..).trans
    have htail := ih (fun p h => hw p (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem occurrence_ground_error {n : ℕ} (s : ℕ) (hs : 0 < s) (xs : List (ℚ × Term n))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) :
    |ground (Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) (occMatrix (expandTerms s xs))) -
      s * ground (Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) (weightedMatrix xs))| ≤ 5/8 * xs.length := by
  rw [← ground_nsmul _ hs, ← map_nsmul]
  apply (ground_perturbation _ _).trans
  rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
  exact occurrence_rounding_norm s xs hw

end HYM072
