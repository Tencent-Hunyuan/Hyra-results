import Formal.Selector
import Formal.Proof.ChainEnergy
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem matrixPeak_isGreatest (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    IsGreatest (spectrum ℝ A) (matrixPeak A) := by
  have h := matrixGround_isLeast _ ha.neg
  rw [← spectrum.neg_eq] at h
  exact ⟨by simpa [matrixPeak] using h.1, fun x hx => by
    have hn : -x ∈ -(spectrum ℝ A) := by simpa using hx
    have := h.2 hn
    dsimp [matrixPeak]; linarith⟩

theorem matrixGround_real_smul (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (c : ℝ) (hc : 0 ≤ c) :
    matrixGround (c • A) = c*matrixGround A := by
  have h := matrixGround_isLeast A ha
  have hg := matrixGround_isLeast _ (ha.smul (show IsSelfAdjoint c from rfl))
  rw [spectrum.smul_eq_smul c A ⟨_,h.1⟩] at hg
  refine le_antisymm (hg.2 ⟨_,h.1,rfl⟩) ?_
  obtain ⟨x,hx,he⟩ := hg.1
  rw [← he]
  exact mul_le_mul_of_nonneg_left (h.2 hx) hc

theorem selector_matrix {M : ℕ} (idle : ℕ) (hD : 0 < M+idle) (Γ t : ℝ)
    (H : Fin M → Matrix ι ι ℂ) :
    let σ : ℝ := M/(M+idle)
    selectorAverage idle Γ t H =
      (3/4:ℝ) • 1 + (σ/(2*Γ)) • (t • 1 - ∑ i, H i) := by
  let D : ℝ := M+idle
  have hd : D ≠ 0 := by change (M:ℝ)+idle ≠ 0; exact_mod_cast hD.ne'
  dsimp only
  unfold selectorAverage
  simp only [smul_add,smul_sub,smul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,← Finset.smul_sum,← add_smul]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have collect (a b c d : ℝ) (U V : Matrix ι ι ℂ) :
      a • U + (b • U - c • V) + d • U = (a+b+d) • U - c • V := by
    simp only [add_smul]; abel
  rw [collect]
  have undo (a b c : ℝ) (U V : Matrix ι ι ℂ) :
      a • U + (b • U - c • V) = (a+b) • U - c • V := by
    simp only [add_smul]; abel
  rw [undo]
  congr 2 <;> dsimp [D] at hd <;> by_cases h : Γ=0 <;> simp [h] <;> field_simp <;> ring

theorem selector_maximum {M : ℕ} (idle : ℕ) (hD : 0 < M+idle) (Γ t : ℝ) (hΓ : 0 < Γ)
    (H : Fin M → Matrix ι ι ℂ) (hh : ∀ i, (H i).IsHermitian) :
    matrixPeak (selectorAverage idle Γ t H) =
      selectorPeak ((M:ℝ)/(M+idle)) Γ t (matrixGround (∑ i, H i)) := by
  let A := ∑ i, H i
  let c : ℝ := (M:ℝ)/(M+idle)/(2*Γ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : A.IsHermitian := isSelfAdjoint_sum _ fun i _ => hh i
  have negid : -((3/4:ℝ) • (1 : Matrix ι ι ℂ)+c • (t • 1 - A)) =
      c • A - (3/4+c*t) • 1 := by simp only [smul_sub,smul_smul,add_smul]; abel
  rw [selector_matrix _ hD, matrixPeak]
  change -matrixGround (-((3/4:ℝ) • 1+c • (t • 1-A))) = _
  rw [negid,matrixGround_sub_scalar _ (ha.smul (show IsSelfAdjoint c from rfl)),
    matrixGround_real_smul A ha _ hc]
  change _ = 3/4+c*(t-matrixGround A)
  ring
end HYM072
