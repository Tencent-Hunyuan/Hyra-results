import Formal.ProductPin
import Formal.Proof.Spectator
import Formal.Proof.WeightedPinSystem
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp

theorem pin_amplitude_normalized : (∑ b : Bool, pinAmplitude b * pinAmplitude b)=1 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  rw [Fintype.sum_bool]
  simp only [pinAmplitude,ite_true,Bool.false_eq_true,ite_false]
  field_simp; nlinarith

theorem pin_register_unit (m : ℕ) : ‖toLp 2 (pinState m)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ x : Config m, (∏ i, pinAmplitude (x i))^2) = _
  simp only [sq, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) b => pinAmplitude b * pinAmplitude b)]
  have hn := pin_amplitude_normalized
  rw [Fintype.sum_bool] at hn
  simp [hn]

private theorem atSite_product {m : ℕ} (u : Fin m) (A : Matrix Bool Bool ℂ) (x y : Config m) :
    atSite u A x y = ∏ j, if j=u then A (x j) (y j) else (1 : Matrix Bool Bool ℂ) (x j) (y j) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ u)]
  simp only [ite_true]
  unfold atSite
  split_ifs with hs
  · have prod : (∏ j ∈ Finset.univ.erase u, if j=u then A (x j) (y j) else (1 : Matrix Bool Bool ℂ) (x j) (y j))=1 := by
      apply Finset.prod_eq_one
      intro j hj
      have h := (Finset.mem_erase.mp hj).1
      simp [h,one_apply,hs j h]
    rw [prod,one_mul]
  · push_neg at hs
    obtain ⟨j,hj,hxy⟩ := hs
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (by simp [hj,hxy,one_apply]),zero_mul]

private theorem double_sum_product {m : ℕ} (f : Fin m → Bool → Bool → ℂ) :
    (∑ x : Config m, ∑ y : Config m, ∏ j, f j (x j) (y j)) =
      ∏ j, ∑ a : Bool, ∑ b : Bool, f j a b := by
  conv_lhs => enter [2,x]; rw [← Fintype.prod_sum]
  exact (Fintype.prod_sum (fun j b => ∑ c, f j b c)).symm

theorem pin_local_expectation {m : ℕ} (u : Fin m) (A : Matrix Bool Bool ℂ) :
    expectPin m (atSite u A) =
      ∑ a : Bool, ∑ b : Bool, (pinAmplitude a:ℂ)*A a b*(pinAmplitude b:ℂ) := by
  let f (j : Fin m) (a b : Bool) : ℂ :=
    (pinAmplitude a:ℂ)*(if j=u then A a b else (1 : Matrix Bool Bool ℂ) a b)*(pinAmplitude b:ℂ)
  have form : expectPin m (atSite u A) = ∑ x : Config m, ∑ y : Config m, ∏ j, f j (x j) (y j) := by
    unfold expectPin
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp only [pinState,Complex.ofReal_prod,atSite_product, f, Finset.prod_mul_distrib]
  rw [form,double_sum_product,Finset.prod_eq_single u]
  · simp [f]
  · intro j _ hj
    simp [f,hj,one_apply, mul_ite,ite_mul,← Complex.ofReal_mul]
    have hn := pin_amplitude_normalized
    rw [Fintype.sum_bool] at hn
    exact_mod_cast hn
  · simp

theorem pin_cancel_expectation {m : ℕ} (i : Fin m) (W v : ℝ) (z : Bool) :
    expectPin m (atSite i (cancelField z W v)) = 0 := by
  rw [pin_local_expectation]
  let E := cancelField z W v
  have rel (b : Bool) : (pinAmplitude b:ℂ) = (ancillaGround b)/(Real.sqrt 5:ℂ) := by
    cases b <;> simp [pinAmplitude,ancillaGround]
  have h := transverse_pin_compression z W v
  change ∑ i, star (ancillaGround i) * ∑ j, E i j * ancillaGround j = 0 at h
  change (∑ i, ∑ j, (pinAmplitude i:ℂ)*E i j*(pinAmplitude j:ℂ))=0
  simp_rw [rel]
  simp [Fintype.sum_bool,ancillaGround,map_ofNat] at h ⊢
  field_simp
  linear_combination h
end HYM072
