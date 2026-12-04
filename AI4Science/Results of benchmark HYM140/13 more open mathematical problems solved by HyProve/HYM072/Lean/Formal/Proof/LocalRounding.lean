import Formal.LocalRounding
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem nearest_dyadic_error (k : ℕ) (x : ℚ) :
    |valueDyadic k (nearestNumerator k x)-x|≤1/(2*(2:ℚ)^k) := by
  let p : ℚ := 2^k
  have pos : 0<p := by dsimp [p]; positivity
  have lo := Int.floor_le (p*x+1/2)
  have hi := Int.lt_floor_add_one (p*x+1/2)
  change |(⌊p*x+1/2⌋:ℚ)/p-x|≤1/(2*p)
  generalize hz : (⌊p*x+1/2⌋:ℤ)=z at *
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem clipped_symmetric_matrix (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b, H a b=H b a)
    (off : ∀ a b, a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k) (u : ℕ) :
    let z := approximateNumerator approx u
    (∀ a b, z a b=z b a) ∧ (∀ a b, a≠b → z a b≤0) ∧
    ∀ a b, |(valueDyadic u (z a b):ℝ)-H a b|<1/(2:ℝ)^u := by
  refine ⟨fun a b => ?_,fun a b ne => ?_,fun a b => ?_⟩
  · simp [approximateNumerator,min_comm a b,max_comm a b,eq_comm]
  · simp [approximateNumerator,ne]
  · let c := approx (u+2) (min a b) (max a b)
    let raw := nearestNumerator u c
    have e₁ := accurate (u+2) (min a b) (max a b)
    have sy : H (min a b) (max a b)=H a b := by rcases le_total a b with l|l <;> simp [min_eq_left l,max_eq_right l,min_eq_right l,max_eq_left l,symm b a]
    rw [sy] at e₁
    have e₂ : |(valueDyadic u raw:ℝ)-(c:ℝ)|≤1/(2*(2:ℝ)^u) := by
      simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using
        (Rat.cast_le (K:=ℝ)).mpr (nearest_dyadic_error u c)
    have e : |(valueDyadic u raw:ℝ)-H a b|<1/(2:ℝ)^u := by
      have tri := abs_sub_le (valueDyadic u raw:ℝ) (c:ℝ) (H a b)
      change |(c:ℝ)-H a b|≤_ at e₁
      rw [pow_add] at e₁
      have pos : 0<(2:ℝ)^u := by positivity
      have strict : 1/(2*(2:ℝ)^u)+1/(2^u*2^2)<1/(2:ℝ)^u := by field_simp; nlinarith
      linarith only [e₁,e₂,tri,strict]
    by_cases ab : a=b
    · simpa only [approximateNumerator,ab,ite_true,c,raw] using e
    · by_cases le : raw≤0
      · simpa only [approximateNumerator,ab,ite_false,min_eq_left le,c,raw] using e
      · have nn := off a b ab
        have pos : 0≤(valueDyadic u raw:ℝ) := by
          have : 0≤raw := by omega
          simp [valueDyadic]; positivity
        have ed := (abs_lt.mp e).2
        change |(valueDyadic u (if a=b then raw else min raw 0):ℝ)-H a b|<_
        rw [if_neg ab,min_eq_right (by omega)]
        simp [valueDyadic,abs_of_nonpos nn]; rw [one_div] at ed; linarith

theorem scaled_local_integer (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin 4) :
    (2:ℚ)^coinPrecision r u v*selectLocal M r u v t H a b=selectNumerator M r u v t H a b ∧
    Even (selectNumerator M r u v t H a b) := by
  let L := max u v
  have factor (k : ℕ) (le : k≤L) : (2:ℚ)^L=(2:ℚ)^(L-k)*2^k := by rw [← pow_add,Nat.sub_add_cancel le]
  have scale (k : ℕ) (le : k≤L) (z : ℤ) :
      (2:ℚ)^(2+r+L)*valueDyadic k z/2^r=4*z*2^(L-k) := by
    simp only [valueDyadic,pow_add]
    rw [factor k le]; field_simp; ring
  have half : (2:ℚ)^(2+r+L)/2=2^(1+r+L) := by simp only [pow_add]; ring
  have tu := scale u (le_max_left ..) (H a b)
  have tv := scale v (le_max_right ..) t
  change (2:ℚ)^(2+r+L)*_= _ ∧ _
  constructor
  · unfold selectLocal selectNumerator
    split_ifs <;> push_cast <;> dsimp only [L] at * <;>
      first | linear_combination half+tv-(M:ℚ)*tu | linear_combination -(M:ℚ)*tu
  · have h : Even ((2:ℤ)^(1+r+L)) := by exact Even.pow_of_ne_zero (by decide) (by omega)
    obtain ⟨k,hk⟩ := h
    by_cases ab : a=b
    · use k+2*t*2^(L-v)-2*M*(H a b)*2^(L-u)
      change (if a=b then (2:ℤ)^(1+r+L)+_ else _)-_=_
      rw [if_pos ab,hk]; ring
    · use -(2*M*(H a b)*2^(L-u))
      simp only [selectNumerator,ab,ite_false]; dsimp [L]; ring
end HYM072
