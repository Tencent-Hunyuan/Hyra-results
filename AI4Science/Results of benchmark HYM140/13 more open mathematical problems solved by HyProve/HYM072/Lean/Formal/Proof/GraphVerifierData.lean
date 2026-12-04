import Formal.GraphVerifierData
import Formal.Proof.ContainmentScales
import Formal.Proof.VerifierTables
import Formal.Proof.GraphRows
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem local_real_hermitian (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ i j,H i j=H j i) :
    (interactionOf H).IsHermitian := by
  ext i j; simp [interactionOf,conjTranspose_apply,symm (pairLabelsEquiv j) (pairLabelsEquiv i)]

theorem rounded_simulator_energy {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symm : ∀ a b,H a b=H b a) (off : ∀ a b,a≠b → H a b≤0)
    (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (u : ℕ) (G : OrderedGraph V) :
    let z := roundedEntries approx u
    |matrixGround (graphOp (interactionOf (fun a b => z a b)) G)-matrixGround (graphOp (interactionOf H) G)|≤
      4*G.edges.card*(1/(2:ℝ)^u) := by
  obtain ⟨sy,_,delta⟩ := clipped_symmetric_matrix H symm off approx accurate u
  apply graph_ground_entry_error _ _ (local_real_hermitian _ symm) (local_real_hermitian _ (by
    intro i j; simp [roundedEntries,sy i j]))
  intro i j
  let a := pairLabelsEquiv i
  let b := pairLabelsEquiv j
  change ‖((roundedEntries approx u a b:ℝ):ℂ)-(H a b:ℂ)‖≤_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact (delta a b).le

theorem measured_graph_bound {V : Type*} [Fintype V] [DecidableEq V] (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symm : ∀ a b,H a b=H b a) (K : ℕ) (bound : ∀ b, ∑ a,|H a b|≤K) (G : OrderedGraph V) :
    |matrixGround (graphOp (interactionOf H) G)|≤G.edges.card*K := by
  apply graph_ground_range _ (local_real_hermitian H symm)
  intro i
  simp only [interactionOf,Complex.norm_real,Real.norm_eq_abs]
  rw [← pairLabelsEquiv.symm.sum_comp]
  simpa [symm (pairLabelsEquiv i)] using bound (pairLabelsEquiv i)

theorem verified_selected_table (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (N M K : ℕ) (hk : 0<K) (hm : 0<M) (mn : M≤N) (bound : ∀ b, ∑ a,|H a b|≤K)
    (a b : ℚ) (ab : a<b) (lo : -(2*(N:ℚ)*K)≤a) (hi : b≤2*N*K) :
    let r := gammaExponent N K
    let u := entryPrecision N M K (b-a)
    let v := midpointPrecision (b-a)
    let T := nearestNumerator v ((a+b)/2)
    let B := selectLocal M r u v T (approximateNumerator approx u)
    ∃ c, tableForEdge approx N M K a b=some c ∧
      (∀ i j, (c.count i j:ℚ)/2^(coinPrecision r u v)=B i j) ∧
      |valueDyadic v T-(a+b)/2|<(b-a)/256 ∧ 4*M*(1/(2:ℚ)^u)≤(b-a)/32 := by
  let Λ : ℚ := 2*N*K
  let r := gammaExponent N K
  let u := entryPrecision N M K (b-a)
  let v := midpointPrecision (b-a)
  let t := nearestNumerator v ((a+b)/2)
  let z := approximateNumerator approx u
  let eps := 1/(2:ℚ)^u
  have hn : 0<N := hm.trans_le mn
  have hp : 0≤Λ := by dsimp [Λ]; positivity
  obtain ⟨E,F,G⟩ := verifier_precision N M K hn hm hk (b-a) (sub_pos.mpr ab)
  change 4*N*eps≤K at E
  change 128*M*eps≤b-a at F
  have midpoint := (nearest_dyadic_error v ((a+b)/2)).trans_lt G
  have mid : |valueDyadic v t|≤129/128*Λ := by
    change -Λ≤a at lo; change b≤Λ at hi
    rw [abs_le]; obtain ⟨l,h⟩ := abs_lt.mp midpoint
    change -((b-a)/256)<valueDyadic v t-(a+b)/2 at l
    change valueDyadic v t-(a+b)/2<(b-a)/256 at h
    constructor <;> linarith
  have cap : 32*Λ≤(2:ℚ)^r := by
    have hn := (gamma_power N K hn hk).1
    have c : 64*(N:ℚ)*K≤(2:ℚ)^r := by exact_mod_cast hn
    dsimp [Λ]; linarith
  obtain ⟨zs,zo,err⟩ := clipped_symmetric_matrix H symm off approx accurate u
  have cols (j : Fin 4) : (M:ℚ)*∑ i,|valueDyadic u (z i j)|≤Λ := by
    have hrow : ∑ i, |(valueDyadic u (z i j):ℝ)| ≤ (K:ℝ)+4*(eps:ℝ) := by
      have each (i : Fin 4) : |(valueDyadic u (z i j):ℝ)|≤|H i j|+(eps:ℝ) := by
        have e := (err i j).le
        have tri := abs_add_le ((valueDyadic u (z i j):ℝ)-H i j) (H i j)
        rw [sub_add_cancel] at tri
        have ep : (eps:ℝ)=1/(2:ℝ)^u := by simp [eps]
        rw [ep]; linarith
      apply (Finset.sum_le_sum fun i _ => each i).trans
      rw [Finset.sum_add_distrib]; simpa using add_le_add_right (bound j) (4*(eps:ℝ))
    have hq : (∑ i,|valueDyadic u (z i j)|)≤(K:ℚ)+4*eps := by exact_mod_cast hrow
    have Mle : (M:ℚ)≤N := by exact_mod_cast mn
    have E' := (mul_le_mul_of_nonneg_left Mle (by positivity : (0:ℚ)≤4*eps))
    have H' := mul_le_mul_of_nonneg_right Mle (Nat.cast_nonneg (α:=ℚ) K)
    have k' : (K:ℚ)≤N*K := by simpa using (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (1:ℚ)≤N) (Nat.cast_nonneg (α:=ℚ) K))
    dsimp [Λ]; nlinarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℚ) M),E,E',H',k']
  obtain ⟨c,check,exactC⟩ := selected_coin_table M r u v t z Λ hp cap mid zs cols zo
  exact ⟨c,check,exactC,midpoint,by change 4*M*eps≤_; linarith only [F]⟩
end HYM072
