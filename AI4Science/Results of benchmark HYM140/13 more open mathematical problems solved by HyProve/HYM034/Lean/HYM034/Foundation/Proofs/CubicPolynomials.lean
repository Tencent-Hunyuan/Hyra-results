module

public import HYM034.Foundation.Proofs.NormalizedMap

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def complexCubic (a b c d : ℂ) (z : ℂ) : ℂ :=
  a * z ^ 3 + b * z ^ 2 * star z + c * z * (star z) ^ 2 + d * (star z) ^ 3

theorem complexCubic_isBigO (a b c d : ℂ) :
    complexCubic a b c d =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  simpa only [complexCubic, pow_zero, pow_one, mul_one, zero_add, add_zero] using!
    (((complexMonomial_isBigO a 3 0).add (complexMonomial_isBigO b 2 1)).add
      (complexMonomial_isBigO c 1 2)).add (complexMonomial_isBigO d 0 3)

private theorem multilinear_update_complex
    {n : ℕ} (p : ℂ [×n]→L[ℝ] ℂ) (v : Fin n → ℂ) (i : Fin n) (z : ℂ) :
    p (Function.update v i z) =
      z.re • p (Function.update v i 1) + z.im • p (Function.update v i Complex.I) := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    p (Function.update v i z) =
        p (Function.update v i (z.re • (1 : ℂ) + z.im • Complex.I)) :=
      congrArg (fun w => p (Function.update v i w)) hz
    _ = _ := by rw [p.map_update_add, p.map_update_smul, p.map_update_smul]

private def tri (p : ℂ [×3]→L[ℝ] ℂ) (x y z : ℂ) : ℂ := p ![x, y, z]

private theorem tri_decomp1 (p : ℂ [×3]→L[ℝ] ℂ) (x y z : ℂ) :
    tri p x y z = x.re • tri p 1 y z + x.im • tri p Complex.I y z := by
  have hv (a : ℂ) : Function.update ![x,y,z] (0 : Fin 3) a = ![a,y,z] := by
    ext i
    fin_cases i <;> rfl
  simpa only [hv, tri] using multilinear_update_complex p ![x,y,z] 0 x

private theorem tri_decomp2 (p : ℂ [×3]→L[ℝ] ℂ) (x y z : ℂ) :
    tri p x y z = y.re • tri p x 1 z + y.im • tri p x Complex.I z := by
  have hv (a : ℂ) : Function.update ![x,y,z] (1 : Fin 3) a = ![x,a,z] := by
    ext i
    fin_cases i <;> rfl
  simpa only [hv, tri] using multilinear_update_complex p ![x,y,z] 1 y

private theorem tri_decomp3 (p : ℂ [×3]→L[ℝ] ℂ) (x y z : ℂ) :
    tri p x y z = z.re • tri p x y 1 + z.im • tri p x y Complex.I := by
  have hv (a : ℂ) : Function.update ![x,y,z] (2 : Fin 3) a = ![x,y,a] := by
    ext i
    fin_cases i <;> rfl
  simpa only [hv, tri] using multilinear_update_complex p ![x,y,z] 2 z

/-- Every real trilinear diagonal on the complex plane is a cubic in `z` and
its conjugate. No complex-linearity of the trilinear map is assumed. -/
theorem trilinear_diagonal_complexCubic (p : ℂ [×3]→L[ℝ] ℂ) :
    ∃ a b c d : ℂ, ∀ z : ℂ, p (fun _ => z) = complexCubic a b c d z := by
  let A := tri p 1 1 1
  let B := tri p Complex.I 1 1 + tri p 1 Complex.I 1 + tri p 1 1 Complex.I
  let C := tri p 1 Complex.I Complex.I + tri p Complex.I 1 Complex.I + tri p Complex.I Complex.I 1
  let D := tri p Complex.I Complex.I Complex.I
  refine ⟨(A - Complex.I * B - C + Complex.I * D) / 8,
    (3 * A - Complex.I * B + C - 3 * Complex.I * D) / 8,
    (3 * A + Complex.I * B + C + 3 * Complex.I * D) / 8,
    (A + Complex.I * B - C - Complex.I * D) / 8, ?_⟩
  intro z
  have he : p (fun _ => z) = A * (z.re : ℂ) ^ 3 +
      B * (z.re : ℂ) ^ 2 * z.im + C * z.re * (z.im : ℂ) ^ 2 + D * (z.im : ℂ) ^ 3 := by
    have hv : (fun _ : Fin 3 => z) = ![z,z,z] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    change tri p z z z = _
    rw [tri_decomp1]
    rw [tri_decomp2 p 1 z z, tri_decomp2 p Complex.I z z,
      tri_decomp3 p 1 1 z, tri_decomp3 p 1 Complex.I z,
      tri_decomp3 p Complex.I 1 z, tri_decomp3 p Complex.I Complex.I z]
    simp only [Complex.real_smul, A, B, C, D]
    ring
  rw [he]
  apply Complex.ext
  all_goals norm_num [complexCubic, Complex.mul_re, Complex.mul_im, pow_succ]
  all_goals ring

end HYM034.Foundation.Construction
