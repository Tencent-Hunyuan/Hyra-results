module

public import HYM034.Foundation.Proofs.HomogeneousDifferential
public import HYM034.Foundation.Proofs.HomogeneousPowers

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics Finset
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The diagonal of every real multilinear form on the plane is a homogeneous
binary polynomial. The degree is unrestricted. -/
theorem multilinear_diagonal_binary {n : ℕ} (p : Plane [×n]→L[ℝ] ℝ) :
    ∃ a : Fin (n + 1) → ℝ, ∀ z : Plane,
      p (fun _ => z) = ∑ j : Fin (n + 1), a j * z.1 ^ (j : ℕ) * z.2 ^ (n - j) := by
  let c : Finset (Fin n) → ℝ :=
    fun s => p (s.piecewise (fun _ => (1, 0)) (fun _ => (0, 1)))
  let a : Fin (n + 1) → ℝ := fun j => ∑ s : Finset (Fin n) with s.card = (j : ℕ), c s
  refine ⟨a, ?_⟩
  intro z
  have hz : (fun _ : Fin n => z) =
      (fun _ => z.1 • (1, 0)) + (fun _ => z.2 • (0, 1)) := by
    funext i
    ext <;> simp
  rw [hz, p.map_add_univ]
  have ht (s : Finset (Fin n)) :
      p (s.piecewise (fun _ => z.1 • (1, 0)) (fun _ => z.2 • (0, 1))) =
        c s * z.1 ^ s.card * z.2 ^ (n - s.card) := by
    have he : s.piecewise (fun _ => z.1 • ((1, 0) : Plane))
        (fun _ => z.2 • ((0, 1) : Plane)) =
        fun i => (s.piecewise (fun _ => z.1) (fun _ => z.2) i) •
          (s.piecewise (fun _ => ((1, 0) : Plane)) (fun _ => ((0, 1) : Plane)) i) := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [he, p.map_smul_univ, Finset.prod_piecewise]
    simp only [univ_inter, prod_const, card_sdiff, inter_univ, card_univ,
      Fintype.card_fin, smul_eq_mul]
    dsimp [c]
    ring
  simp_rw [ht]
  let count : Finset (Fin n) → Fin (n + 1) := fun s =>
    ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin n))) count]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (Finset.univ.filter (fun s => count s = j)) =
      Finset.univ.filter (fun s : Finset (Fin n) => s.card = (j : ℕ)) by
    ext s
    simp [count, Fin.ext_iff]]
  simp only [a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

/-- A homogeneous analytic scalar function is precisely its homogeneous
Taylor term, and therefore a binary polynomial. -/
theorem analytic_homogeneous_binary {H : Plane → ℝ} {n : ℕ}
    (ha : AnalyticAt ℝ H 0)
    (hO : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n))
    (hh : ∀ (t : ℝ) z, H (t • z) = t ^ n * H z) :
    ∃ a : Fin (n + 1) → ℝ, ∀ z : Plane,
      H z = ∑ j : Fin (n + 1), a j * z.1 ^ (j : ℕ) * z.2 ^ (n - j) := by
  obtain ⟨p, hp⟩ := analytic_leading_homogeneous ha hO
  have he (z : Plane) : H z = p (fun _ => z) := by
    have hhom (t : ℝ) (x : Plane) :
        H (t • x) - p (fun _ => t • x) = t ^ n • (H x - p (fun _ => x)) := by
      rw [hh, p.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    exact sub_eq_zero.mp (homogeneous_eq_zero_of_higher_order hhom hp z)
  obtain ⟨a, ha⟩ := multilinear_diagonal_binary p
  exact ⟨a, fun z => (he z).trans (ha z)⟩

end HYM034.Foundation.Construction
