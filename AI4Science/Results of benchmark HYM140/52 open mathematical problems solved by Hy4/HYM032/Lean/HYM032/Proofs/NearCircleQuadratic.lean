module

public import HYM032.Proofs.QuadraticCurveBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM032.Construction

theorem near_circle_C2_bound {g : ℝ → Plane} (hg : ContDiff ℝ ∞ g)
    (he : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j (fun s => g s-circlePoint 1 s) t‖ ≤ 1/100)
    {n : ℕ} (hn : n ≤ 2) (t : ℝ) : ‖iteratedDeriv n g t‖ ≤ 100 := by
  have hd := iteratedDeriv_fun_sub (x:=t)
    (hg.contDiffAt.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp))
    ((circlePoint_smooth 1).contDiffAt.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp))
  have hh := he n hn t
  rw [hd] at hh
  have hc : ‖iteratedDeriv n (circlePoint 1) t‖ ≤ 64 := by
    interval_cases n
    · simpa only [iteratedDeriv_zero] using (norm_circlePoint_le 1 t).trans (by norm_num)
    · have h := ellipse_first_bound (ContinuousLinearMap.id ℝ Plane) (by norm_num : (0:ℝ)≤1) t
      simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,one_mul,mul_one] at h
      simpa only [iteratedDeriv_one] using h.trans (by linarith [Real.pi_le_four])
    · have h := ellipse_second_bound (ContinuousLinearMap.id ℝ Plane) (by norm_num : (0:ℝ)≤1) t
      simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.norm_id,one_mul,mul_one] at h
      exact h.trans (by nlinarith [Real.pi_pos,Real.pi_le_four])
  have ht := norm_le_norm_sub_add (iteratedDeriv n g t) (iteratedDeriv n (circlePoint 1) t)
  linarith

def quadraticPerturbation (r : ℝ) (a b : Plane →L[ℝ] ℝ) (v x : Plane) : Plane :=
  x+r • quadraticRankOne a b v x

theorem quadraticPerturbation_smooth (r : ℝ) (a b : Plane →L[ℝ] ℝ) (v : Plane)
    {g : ℝ → Plane} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun s => quadraticPerturbation r a b v (g s)) := by
  exact hg.add (((a.contDiff.comp hg).mul (b.contDiff.comp hg)).smul contDiff_const |>.const_smul r)

theorem quadraticPerturbation_near_circle (r : ℝ) (a b : Plane →L[ℝ] ℝ) (v : Plane)
    {g : ℝ → Plane} (hg : ContDiff ℝ ∞ g) (hr : 0 ≤ r)
    (he : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j (fun s => g s-circlePoint 1 s) t‖ ≤ 1/200)
    (hs : r*(40000*‖a‖*‖b‖*‖v‖) ≤ 1/200) :
    ∀ j ≤ 2, ∀ t,
      ‖iteratedDeriv j (fun s => quadraticPerturbation r a b v (g s)-circlePoint 1 s) t‖ ≤ 1/100 := by
  intro j hj t
  have hq : ContDiff ℝ ∞ (fun s => quadraticRankOne a b v (g s)) :=
    ((a.contDiff.comp hg).mul (b.contDiff.comp hg)).smul contDiff_const
  have hid : (fun s => quadraticPerturbation r a b v (g s)-circlePoint 1 s)=
      (fun s => (g s-circlePoint 1 s)+r • quadraticRankOne a b v (g s)) := by
    funext s
    dsimp [quadraticPerturbation]
    abel
  rw [hid,iteratedDeriv_fun_add
    ((hg.sub (circlePoint_smooth 1)).contDiffAt.of_le (by simp))
    ((hq.const_smul r).contDiffAt.of_le (by simp)),iteratedDeriv_fun_const_smul_field]
  have hb := quadraticRankOne_C2_bound a b v hg
    (fun n hn u => near_circle_C2_bound hg
      (fun k hk s => (he k hk s).trans (by norm_num)) hn u) hj t
  have hh := norm_add_le (iteratedDeriv j (fun s => g s-circlePoint 1 s) t)
    (r • iteratedDeriv j (fun s => quadraticRankOne a b v (g s)) t)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at hh
  have hm := mul_le_mul_of_nonneg_left hb hr
  linarith [he j hj t]

end HYM032.Construction
