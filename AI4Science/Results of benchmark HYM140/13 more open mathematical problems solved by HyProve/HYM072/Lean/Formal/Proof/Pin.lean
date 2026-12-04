import Formal.Pin
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder

theorem palette_is_fixed : palette (3/4) (9/2) (-11/2) = fixedInteraction := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [palette, fixedInteraction, pairIndex, hStar, spinSign]

theorem palette_hermitian (r s f : ℝ) : (palette r s f).IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [palette, spinSign]

theorem fixed_stoquastic (i j : Bool × Bool) (h : i ≠ j) :
    (fixedInteraction i j).im = 0 ∧ (fixedInteraction i j).re ≤ 0 := by
  rw [← palette_is_fixed]
  rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [palette, spinSign]

theorem pin_gap_positive (r s f : ℝ) (hf : f < 0) (hsep : 5/4 < r-s-f) :
    0 < pinGap r s f := lt_min (by linarith) (by linarith)

theorem pin_psd (r s f : ℝ) :
    (palette r s f - (s+f) • (1 : Interaction) -
      pinGap r s f • (1-pinProjector)).PosSemidef := by
  let γ := pinGap r s f
  let v : Bool × Bool → ℂ := fun i => if i.2 then 0 else if i.1 then -1 else 2
  let extra : Bool × Bool → ℝ := fun i =>
    if i.2 then (if i.1 then -2*f-γ else 0) else r-s-f-5/4-γ
  have hn (i) : 0 ≤ extra i := by
    rcases i with ⟨a,b⟩
    have hu := min_le_left (r-s-f-5/4) (-2*f)
    have hv := min_le_right (r-s-f-5/4) (-2*f)
    cases a <;> cases b <;> simp [extra,γ,pinGap] <;> linarith
  have hd : (diagonal (fun i => (extra i : ℂ))).PosSemidef :=
    PosSemidef.diagonal fun i => by simpa using hn i
  have h : palette r s f - (s+f) • (1 : Interaction) - γ • (1-pinProjector) =
      diagonal (fun i => (extra i : ℂ)) + (1/2 : ℝ) • vecMulVec v (star v) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [palette, spinSign, one_apply, pinProjector, Matrix.diagonal_apply, extra,
        v, Matrix.vecMulVec, Complex.real_smul] <;> push_cast <;> norm_num [map_ofNat] <;> ring <;> simp [map_ofNat] <;> ring
  exact h ▸ hd.add ((posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 1/2))

theorem pin_local_ground (r s f : ℝ) :
    palette r s f *ᵥ (Pi.single (false,true) 1) =
      ((s+f : ℝ) : ℂ) • (Pi.single (false,true) 1) := by
  rw [mulVec_single_one]
  ext ⟨a,b⟩
  cases a <;> cases b <;> simp [palette,spinSign,Pi.single_apply]

end HYM072
