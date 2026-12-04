import Formal.AffineChain
import Formal.Proof.PromiseKarp
import Formal.Proof.PromisePolynomial
import Formal.Proof.OccurrenceCertificate
import Mathlib.Tactic
namespace HYM072
namespace PromiseKarp
open Polynomial Turing

private theorem bound_properties (P : ℕ → ℚ[X]) (k : ℕ) (coeff : ∀ i,i≤k → nonnegativeCoeffs (P i)) :
    (∀ n,0<reciprocalPolynomial P k n) ∧ Monotone (reciprocalPolynomial P k) ∧
    ∀ n,reciprocalPolynomial P k n ≤ (↑((gapMajorant (naturalMajorant ∘ P) k).eval n) : ℝ) := by
  let p (i n : ℕ) : ℝ := ↑((P i).eval (n:ℚ))
  have nn (i n : ℕ) (hi : i≤k) : 0≤p i n := by
    apply Rat.cast_nonneg.mpr; rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (coeff i hi j) (by positivity)
  have mono (i : ℕ) (hi : i≤k) : Monotone (p i) := fun _ _ h => Rat.cast_le.mpr (nonnegative_eval_mono _ (coeff i hi) h)
  have dom (i n : ℕ) : p i n≤(↑((naturalMajorant (P i)).eval n) : ℝ) := by
    dsimp only [p]; exact_mod_cast natural_majorant_bound (P i) n
  induction k with
  | zero =>
    refine ⟨fun n => by change 0<1+p 0 n; linarith [nn 0 n le_rfl],?_,?_⟩
    · intro a b h; change 1+p 0 a≤1+p 0 b; linarith [mono 0 le_rfl h]
    · intro n; change 1+p 0 n≤_; simp only [gapMajorant,eval_add,eval_one,Nat.cast_add,Nat.cast_one]; exact add_le_add_right (dom 0 n) 1
  | succ k ih =>
    obtain ⟨pos,inc,upper⟩ := ih (fun i hi => coeff i (by omega)) (fun i n hi => nn i n (by omega)) (fun i hi => mono i (by omega))
    have step (n : ℕ) : reciprocalPolynomial P (k+1) n=2*reciprocalPolynomial P k n*(1+p (k+1) n) := rfl
    refine ⟨fun n => by rw [step]; exact mul_pos (mul_pos (by norm_num) (pos _)) (by linarith [nn (k+1) n le_rfl]),?_,?_⟩
    · intro a b h; rw [step,step]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (inc h) (by norm_num)) (add_le_add_right (mono _ le_rfl h) _)
        (by linarith [nn (k+1) a le_rfl]) (mul_nonneg (by norm_num) (pos b).le)
    · intro n; rw [step]
      simp only [gapMajorant,eval_mul,eval_ofNat,eval_add,eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Function.comp_apply]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (upper n) (by norm_num)) (add_le_add_right (dom (k+1) n) _)
        (by linarith [nn (k+1) n le_rfl]) (by positivity)

theorem affine_chain_many_one (k : ℕ) (valid : ℕ → Bits → Prop) (win : ℕ → Bits → EnergyWindow)
    (P : ℕ → ℚ[X]) (D : ℕ → ℕ[X]) (f : ℕ → Bits → Bits) (e : ℕ → Bits → AffineEstimate)
    (contract : StageContract k valid win P f e)
    (sim : ∀ i, i<k → Simulator (valid i) (f i) (fun w => (D i).eval (w.length+⌈1/gap (win i w)⌉₊))) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,valid 0 w →
      1/(↑((P 0).eval (w.length:ℚ)) : ℝ)≤gap (win 0 w) →
      g w=chain f k w ∧ valid k (g w) ∧ 1/reciprocalPolynomial P k (g w).length≤gap (win k (g w)) ∧
      (composite f e k w).Fits (win 0 w) (win k (g w)) ∧
      ((win 0 w).energy≤(win 0 w).lower → (win k (g w)).energy≤(win k (g w)).lower) ∧
      ((win 0 w).upper≤(win 0 w).energy → (win k (g w)).upper≤(win k (g w)).energy) := by
  let admissible (i : ℕ) (w : Bits) := valid i w ∧ 1/reciprocalPolynomial P i w.length≤gap (win i w)
  let budget (i : ℕ) := (D i).comp (X+gapMajorant (naturalMajorant ∘ P) i)
  have bounds (i : ℕ) (hi : i≤k) := bound_properties P i (fun j hj => contract.coefficients j (by omega))
  have step (i : ℕ) (hi : i<k) (w) (h : admissible i w) : admissible (i+1) (f i w) := by
    let y := f i w
    let G := reciprocalPolynomial P i y.length
    let p : ℝ := ↑((P (i+1)).eval (y.length:ℚ))
    have legal := contract.output i hi w h.1
    have pp : 0<p := Rat.cast_pos.mpr (contract.positive _ (by omega) _ legal)
    have gp : 0<G := (bounds i hi.le).1 _
    have prior : 1/G≤gap (win i w) :=
      (one_div_le_one_div_of_le ((bounds i hi.le).1 _) ((bounds i hi.le).2.1 (contract.length i hi w h.1))).trans h.2
    have fit := contract.fits i hi w h.1
    have mult := mul_le_mul (contract.scale i hi w h.1) prior (one_div_pos.mpr gp).le fit.1.le
    refine ⟨legal,le_trans ?_ (affine_gap _ _ _ fit (contract.error i hi w h.1))⟩
    calc
      1/(2*G*(1+p)) ≤ 3/4*(1/p*(1/G)) := by field_simp; nlinarith [mul_pos gp pp]
      _ ≤ _ := by change 1/p*(1/G)≤(e i w).scale*gap (win i w) at mult; dsimp only [gap] at mult; linarith only [mult]
  let time (i : ℕ) (w : Bits) := (D i).eval (w.length+⌈1/gap (win i w)⌉₊)
  have S (i) (hi : i<k) : Simulator (admissible i) (f i) (time i) :=
    { (sim i hi) with runs := fun w h => (sim i hi).runs w h.1 }
  have B (i) (hi : i<k) (w : Bits) (h : admissible i w) : time i w≤(budget i).eval w.length := by
    have gp := (bounds i hi.le).1 w.length
    have pos := (one_div_pos.mpr gp).trans_le h.2
    have inv : 1/gap (win i w)≤reciprocalPolynomial P i w.length := by
      rw [div_le_iff₀ pos]; have hyp := (div_le_iff₀ gp).mp h.2; simpa only [mul_comm] using hyp
    have ce := Nat.ceil_le.mpr (inv.trans ((bounds i hi.le).2.2 w.length))
    simpa [time,budget,eval_comp,eval_add] using nat_poly_mono (D i) (Nat.add_le_add_left ce w.length)
  obtain ⟨g,poly,agrees⟩ := fixed_chain_cutoff admissible f time budget k S B step
  refine ⟨g,poly,?_⟩; intro w hw start
  have pp : 0<(↑((P 0).eval (w.length:ℚ)) : ℝ) := Rat.cast_pos.mpr (contract.positive 0 (by omega) _ hw)
  have initial : admissible 0 w := ⟨hw,(one_div_le_one_div_of_le pp (by change _≤1+_; linarith)).trans start⟩
  obtain ⟨last,eq⟩ := agrees w initial
  have path (i : ℕ) (hi : i≤k) : valid i (chain f i w) ∧ (composite f e i w).Fits (win 0 w) (win i (chain f i w)) := by
    induction i with
    | zero => exact ⟨hw,affine_identity _⟩
    | succ i ih =>
      obtain ⟨s,fit⟩ := ih (by omega)
      exact ⟨contract.output _ (by omega) _ s,affine_compose _ _ _ _ _ fit (contract.fits _ (by omega) _ s)⟩
  have fits := (path k le_rfl).2
  rw [← eq] at fits
  exact ⟨eq,last.1,last.2,fits,affine_preserves_decision _ _ _ fits⟩

end PromiseKarp
end HYM072
