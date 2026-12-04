import Formal.TableArithmetic
import Formal.Proof.UniformRounding
import Formal.Proof.CoinTableMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding Polynomial PortableFormula
variable {A : Format}

theorem clog_small {n : A.Val→ℕ} (N : Maps A natural n) : Small A (fun x => Nat.clog 2 (n x)) := by
  apply small_dom (small_bits N); intro x
  apply Nat.clog_le_of_le_pow
  have pos : 0<(uint (n x)).length := by simp [uint_size]
  exact ((payload_fits pos).mp (by simp [uint_size]; omega)).le

theorem tolerance_small {f : A.Val→ℚ} (F : RatMap A f) : Small A (fun x => tolerancePower (f x)) :=
  small_dom (small_add (small_const A 1) (clog_small (rational_ceil F))) (fun x => by simp [tolerancePower])

theorem approximate_numerator_map (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    {u : A.Val→ℕ} (U : Maps A natural u) (cap : Small A u) (a b : Fin 4) :
    RatMap A (fun x => (approximateNumerator (approximatingValues q) (u x) a b:ℚ)) := by
  have inp := unary_map (add_map U (constant A natural 2)) (small_add cap (small_const A 2))
  have val := rational_fraction (compose inp (alg (min a b) (max a b)))
  have z := nearest_numerator_map U cap val
  by_cases eq : a=b
  · simpa [approximateNumerator,eq,approximatingValues,Function.comp_def] using z
  · have clipped := rational_choose (rational_less z (rational_constant 0)) z (rational_constant 0)
    convert clipped using 1
    funext x
    simp [approximateNumerator,eq,approximatingValues,Function.comp_def,min_def]
    split_ifs <;> norm_cast at * <;> omega

theorem table_counts_map {B : A.Val→Matrix (Fin 4) (Fin 4) ℚ} {R : A.Val→ℕ}
    (rm : Maps A natural R) (cap : Small A R) (entries : ∀ i j,RatMap A (fun x => B x i j))
    (T : (x : A.Val)→CoinTable (2^(R x))) (h : ∀ x,checkedCoins (B x) (R x)=some (T x)) :
    TableAccess A R T := by
  refine ⟨rm,cap,fun a b => ?_⟩
  have res := rational_floor (rational_mul (rational_nat (power_map rm cap)) (entries a b))
  convert res using 1
  funext x
  have eq := h x; simp only [checkedCoins] at eq
  split at eq
  · have hit := (congrArg (fun c : CoinTable (2^(R x)) => c.count a b) (Option.some.inj eq)).symm
    simpa [matrixCoins] using hit
  · contradiction

theorem idle_table_access {R : A.Val→ℕ} (rm : Maps A natural R) (cap : Small A R)
    (T : (x : A.Val)→CoinTable (2^(R x))) (h : ∀ x,checkedCoins idleLocal (R x)=some (T x)) :
    TableAccess A R T :=
  table_counts_map rm cap (fun i j => rational_constant (idleLocal i j)) T h

theorem selected_table_access (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    {M r u v : A.Val→ℕ} {a b : A.Val→ℚ}
    (mm : Maps A natural M) (rr : Maps A natural r) (uu : Maps A natural u) (vv : Maps A natural v)
    (rs : Small A r) (us : Small A u) (vs : Small A v) (aa : RatMap A a) (bb : RatMap A b)
    (T : (x : A.Val)→CoinTable (2^(coinPrecision (r x) (u x) (v x))))
    (ok : ∀ x,checkedCoins (selectLocal (M x) (r x) (u x) (v x) (nearestNumerator (v x) ((a x+b x)/2))
      (approximateNumerator (approximatingValues q) (u x))) (coinPrecision (r x) (u x) (v x))=some (T x)) :
    TableAccess A (fun x => coinPrecision (r x) (u x) (v x)) T := by
  have rm := add_map (add_map (constant A natural 2) rr) (max_map uu vv)
  have cap := small_add (small_add (small_const A 2) rs) (small_dom (small_add us vs) (f:=fun x => max (u x) (v x)) (fun x => by omega))
  have t := nearest_numerator_map vv vs (rational_div (rational_add aa bb) (rational_constant 2))
  have powr := rational_nat (power_map rr rs)
  have powu := rational_nat (power_map uu us)
  have powv := rational_nat (power_map vv vs)
  have head := rational_add (rational_constant (1/2)) (rational_div (rational_div t powv) powr)
  apply table_counts_map rm cap _ T ok
  intro i j
  have z := approximate_numerator_map q alg uu us i j
  have term := rational_div (rational_mul (rational_nat mm) (rational_div z powu)) powr
  by_cases ij : i=j
  · simpa only [selectLocal,ij,ite_true,valueDyadic,Nat.cast_pow,Nat.cast_ofNat] using rational_sub head term
  · simpa only [selectLocal,ij,ite_false,valueDyadic,Nat.cast_pow,Nat.cast_ofNat] using rational_sub (rational_constant 0) term
end HYM072.PolynomialMaps
