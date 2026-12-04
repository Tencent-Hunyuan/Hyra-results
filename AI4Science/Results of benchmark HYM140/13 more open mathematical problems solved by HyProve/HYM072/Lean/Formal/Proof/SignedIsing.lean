import Formal.SignedIsing
import Formal.Proof.IsingEnergy
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped Kronecker ComplexOrder

theorem signed_ising_energy {n m : ℕ} (T : QMatrix n) (herm : T.IsHermitian) (f : Fin m→ℝ)
    (positive : ∀ i,0≤f i) (d : ℝ) (hd : 1≤d) (u v : Fin m→Fin n) (K : ℝ)
    (bound : ∀ x,(∑ y,‖T x y‖)≤K) :
    let E := matrixGround (isingLogical T f u v)
    let H := matrixGround (isingPhysical T f d u v)
    let k := (∑ i,f i*d^2)
    E-k≤H ∧ H≤E-k+K*(m*(2/(d^2+1))) := by
  let s (x : Config n) := fun i => isingSign (x (u i)) (x (v i))
  let w (x : Config n) := isingProduct d (s x)
  let F (x : Config n) := isingSites f d (s x)
  let e (x : Config n) := ∑ i,isingFloor (f i) d (s x i)
  let k := ∑ i,f i*d^2
  have ss (x : Config n) (i : Fin m) : |s x i|≤1 := by
    dsimp only [s,isingSign]; cases x (u i) <;> cases x (v i) <;> norm_num [spinSign]
  have spec (x : Config n) := ising_sites_floor f positive d hd (fun i => x (u i)) (fun i => x (v i))
  have near (x y : Config n) := ising_product_overlap d hd (s x) (s y) (ss x) (ss y)
  have unit (x : Config n) : ‖toLp 2 (w x)‖=1 := by
    have val := (near x x).2.2 rfl
    change inner ℝ (toLp 2 (w x)) (toLp 2 (w x))=1 at val
    rw [real_inner_self_eq_norm_sq] at val
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using val)
  have result := conditional_ground_energy T herm F e w unit (fun x => (spec x).1) (fun x => (spec x).2)
    (m*(2/(d^2+1))) K (by positivity) (fun x y => by rw [abs_of_nonneg (near x y).1]; exact (near x y).2.1) bound
  have zh (i : Fin m) : (localZZ (u i) (v i)).IsHermitian := by
    apply isHermitian_diagonal_iff.mpr; intro x
    cases a : x (u i) <;> cases b : x (v i) <;> simp [IsSelfAdjoint,zSign,a,b]
  have lh : (isingLogical T f u v).IsHermitian :=
    herm.sub (isSelfAdjoint_sum _ (fun i _ => (zh i).smul (show IsSelfAdjoint (f i) from rfl)))
  have diag : T + diagonal (fun x => (e x:ℂ))=isingLogical T f u v-k • 1 := by
    ext x y
    simp only [isingLogical,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
      localZZ,diagonal_apply,one_apply,Complex.real_smul]
    by_cases eq : x=y
    · subst y; simp only [ite_true,mul_one,e,Complex.ofReal_sum,k]
      have floorEq (i : Fin m) : (isingFloor (f i) d (s x i):ℂ)=
          -((f i*d^2:ℝ):ℂ)-(f i:ℂ)*(zSign (u i) x*zSign (v i) x) := by
        rw [(ising_fibre_floor (f i) d (positive i) hd (x (u i)) (x (v i))).2.2]
        cases a : x (u i) <;> cases b : x (v i) <;> simp [spinSign,zSign,a,b] <;> push_cast <;> ring
      simp_rw [floorEq]; rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib]; abel
    · simp [eq]
  dsimp only at result
  rw [diag,matrixGround_sub_scalar _ lh] at result
  exact result

theorem signed_ising_thresholds {n m : ℕ} (T : QMatrix n) (herm : T.IsHermitian) (f : Fin m→ℚ)
    (pos : ∀ i,0≤f i) (u v : Fin m→Fin n) (K a b : ℚ) (nn : 0≤K) (ab : a<b)
    (bound : ∀ x,(∑ y,‖T x y‖)≤(K:ℝ)) :
    let d := signedScale m K (b-a)
    let k := ∑ i,f i*d^2
    let E := matrixGround (isingLogical T (fun i => (f i:ℝ)) u v)
    let H := matrixGround (isingPhysical T (fun i => (f i:ℝ)) d u v)
    (∀ i,0 ≤ isingCoupling (f i) d ∧ 0 ≤ isingField (f i) d) ∧
    |H-(E-(k:ℝ))|≤((b-a:ℚ):ℝ)/4 ∧
    (E≤a → H≤((a-k+(b-a)/4:ℚ):ℝ)) ∧ ((b:ℝ)≤E → ((b-k-(b-a)/4:ℚ):ℝ)≤H) ∧
    (b-k-(b-a)/4)-(a-k+(b-a)/4)=(b-a)/2 := by
  let d := signedScale m K (b-a)
  have one : 1≤d := Nat.le_max_left .. 
  have dg : (1:ℝ)≤d := by exact_mod_cast one
  have dq : (1:ℚ)≤d := by exact_mod_cast one
  have ceil := (Nat.le_ceil (8*m*K/(b-a))).trans (by dsimp [d,signedScale]; exact_mod_cast Nat.le_max_right 1 ⌈8*m*K/(b-a)⌉₊ : (⌈8*m*K/(b-a)⌉₊:ℚ)≤d)
  have cap := (div_le_iff₀ (sub_pos.mpr ab)).mp ceil
  have cap' : 8*(m:ℝ)*K≤(d:ℝ)*((b:ℝ)-a) := by exact_mod_cast cap
  have gab : (a:ℝ)<b := by exact_mod_cast ab
  have err : (K:ℝ)*(m*(2/((d:ℝ)^2+1)))≤((b:ℝ)-a)/4 := by
    have step : (d:ℝ)≤(d:ℝ)^2+1 := by nlinarith [sq_nonneg ((d:ℝ)-1)]
    have bigger := mul_le_mul_of_nonneg_right step (sub_nonneg.mpr gab.le)
    field_simp; nlinarith only [cap',bigger]
  have lower := signed_ising_energy T herm (fun i => (f i:ℝ)) (fun i => by exact_mod_cast pos i) d dg u v K bound
  dsimp only at lower ⊢
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨fun i => ⟨mul_nonneg (pos i) (by positivity),mul_nonneg (pos i) (by nlinarith [sq_nonneg ((d:ℚ)-1)])⟩,?_,?_,?_,by ring⟩
  all_goals dsimp only [d] at lower err; push_cast
  · rw [abs_le]; constructor <;> linarith [lower.1,lower.2]
  · intro h; linarith [lower.2]
  · intro h; linarith [lower.1]
end HYM072
