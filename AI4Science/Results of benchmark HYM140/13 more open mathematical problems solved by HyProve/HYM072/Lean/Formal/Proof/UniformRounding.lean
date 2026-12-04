import Formal.UniformRounding
import Formal.Proof.RationalMaps
import Formal.Proof.DigitMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding Polynomial
variable {A : Format} {f g : A.Val→ℚ}

theorem rational_sub (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using rational_add F (rational_neg G)
theorem rational_div (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x/g x) := by
  simpa only [div_eq_mul_inv] using rational_mul F (rational_inv G)
theorem rational_max (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => max (f x) (g x)) := by
  convert rational_choose (rational_less G F) F G using 1
  funext x; by_cases h : g x<f x <;> simp [h,max_def,not_le.mpr,not_lt.mp] at * <;> omega

theorem signed_floor_map (F : RatMap A f) : RatMap A (fun x => (⌊f x⌋:ℤ)) := by
  have p := rational_floor F
  have n := rational_ceil (rational_neg F)
  have q := rational_sub (rational_nat p) (rational_nat n)
  convert q using 1
  funext x
  change (⌊f x⌋:ℚ)=(⌊f x⌋₊:ℚ)-(⌈-f x⌉₊:ℚ)
  rw [←Int.floor_toNat,←Int.ceil_toNat,Int.ceil_neg]
  exact_mod_cast (show ⌊f x⌋=(⌊f x⌋.toNat:ℤ)-(-⌊f x⌋).toNat by omega)

theorem nearest_numerator_map {k : A.Val→ℕ} (K : Maps A natural k) (sz : Small A k) (F : RatMap A f) :
    RatMap A (fun x => (nearestNumerator (k x) (f x):ℚ)) := by
  have q := signed_floor_map (rational_add (rational_mul (rational_nat (power_map K sz)) F) (rational_constant (1/2)))
  simpa only [nearestNumerator,Nat.cast_pow,Nat.cast_ofNat] using q

theorem precision_map (F : RatMap A f) : Maps A natural (fun x => tolerancePower (f x)) :=
  max_map (constant A natural 1) (clog_map (rational_ceil F))

theorem unary_map {k : A.Val→ℕ} (K : Maps A natural k) (sz : Small A k) : Maps A unaryFormat k := by
  obtain ⟨P,p⟩ := sz
  have r := range_writer A _ (constant (A.pair natural) raw [true]) k K P p
  apply read_bits
  convert r using 1
  funext x
  change List.replicate (k x) true=ranges (fun _ => [true]) (k x)
  generalize k x=m
  induction m with
  | zero => rfl
  | succ m ih => simp only [ranges,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.replicate_succ'] at ih ⊢; rw [ih]

theorem entry_precision_map {n m : A.Val→ℕ} (N : Maps A natural n) (M : Maps A natural m) (K : ℕ)
    (gap : RatMap A f) : Maps A natural (fun x => entryPrecision (n x) (m x) K (f x)) :=
  precision_map (rational_add (rational_constant 1) (rational_max
    (rational_div (rational_mul (rational_constant 4) (rational_nat N)) (rational_constant K))
    (rational_div (rational_mul (rational_constant 128) (rational_nat M)) gap)))

theorem midpoint_precision_map (gap : RatMap A f) : Maps A natural (fun x => midpointPrecision (f x)) :=
  precision_map (rational_add (rational_constant 1) (rational_div (rational_constant 128) gap))

end HYM072.PolynomialMaps
