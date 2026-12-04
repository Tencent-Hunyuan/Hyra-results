import Formal.Expansion
import Formal.WireLength
import Formal.Proof.Expansion
import Formal.Proof.WireLength
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem uint_size (n : ℕ) : (uint n).length = 2*(payload n).length+1 := by
  simp [uint,unarySize]; omega

theorem payload_fits {n k : ℕ} (hk : 0 < k) :
    (payload n).length ≤ k ↔ n < 2^k := by
  by_cases hn : n=0
  · subst n; simp [payload]; omega
  · simp [payload,hn,Nat.digits_length_le_iff (by decide : 1 < 2)]

theorem crude_uint_size (n : ℕ) : (uint n).length ≤ 2*(n+1)+1 := by
  rw [uint_size]
  gcongr
  exact (payload_fits (by omega)).mpr (by simpa [pow_succ] using
    (n.lt_two_pow_self.trans_le (by omega : 2^n ≤ 2^n*2)))

theorem affine_threshold_bits (s : ℕ) (q : Fraction) (m : ℤ) :
    ((affineThreshold s q m).bits).length ≤ 4*q.bits.length + 2*(s+m.natAbs)+5 := by
  let N := q.bits.length
  have hN : 0 < N := by simp [N,Fraction.bits]
  have hn : (payload q.numerator).length ≤ N := by simp [N,Fraction.bits,uint_size]; omega
  have hd : (payload q.denominator).length ≤ N := by simp [N,Fraction.bits,uint_size]; omega
  have hp := (payload_fits hN).mp hn
  have hq := (payload_fits hN).mp hd
  have hab : (signedNumerator q).natAbs = q.numerator := by
    unfold signedNumerator; split <;> simp
  have hmag : (affineThreshold s q m).numerator ≤ (s+m.natAbs)*2^N := by
    apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hab,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hp.le) (Nat.mul_le_mul_left _ hq.le)
  have hfit : (payload (affineThreshold s q m).numerator).length ≤ N+(s+m.natAbs) := by
    apply (payload_fits (by omega)).mpr
    rw [pow_add,mul_comm]
    exact hmag.trans_lt (Nat.mul_lt_mul_of_pos_right (s+m.natAbs).lt_two_pow_self (by positivity))
  change (Fraction.bits (affineThreshold s q m)).length ≤ _
  conv_lhs => simp only [Fraction.bits,List.length_append,List.length_singleton,uint_size]
  change 1+_+ (2*(payload q.denominator).length+1) ≤ _
  change _ ≤ 4*N+2*(s+m.natAbs)+5
  omega

theorem validated_scale_cap (N m : ℕ) (D g : ℚ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hg : 0 < g) (cap : 8*(m:ℚ) ≤ 9*N*D*g) :
    (occurrenceScale m g : ℚ) ≤ 10*N*D := by
  have hn : (1:ℚ) ≤ N := by exact_mod_cast hN
  have hnd := one_le_mul_of_one_le_of_one_le hn hD
  have h := Nat.ceil_lt_add_one (show (0:ℚ) ≤ 8*m/g by positivity)
  have h' := (div_le_iff₀ hg).mpr cap
  unfold occurrenceScale
  rw [Nat.cast_max]
  simp only [Nat.cast_one]; exact max_le (by linarith) (by linarith)

theorem validated_repeat_cap (N s : ℕ) (D w : ℚ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hw : 0 ≤ w) (hwd : w ≤ D) (hs : (s:ℚ) ≤ 10*N*D) :
    (repeats s w : ℚ) ≤ 11*N*D^2 := by
  have hn : (1:ℚ) ≤ N := by exact_mod_cast hN
  have hd2 : 1 ≤ D^2 := one_le_pow₀ hD
  have hp := mul_le_mul hs hwd hw (by positivity)
  have hnd := one_le_mul_of_one_le_of_one_le hn hd2
  have hr := (abs_le.mp (repetition_error s w hw)).2
  nlinarith

theorem repeated_labels_cap {α : Type} (s : ℕ) (xs : List (Fraction × α)) (C : ℚ)
    (h : ∀ p ∈ xs, (repeats s p.1.value : ℚ) ≤ C) :
    ((repeatedLabels s xs).length : ℚ) ≤ xs.length*C := by
  induction xs with
  | nil => simp [repeatedLabels]
  | cons p xs ih =>
    obtain ⟨q,u⟩ := p
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hh := h _ List.mem_cons_self
    change (((List.replicate (repeats s q.value) u ++ repeatedLabels s xs).length : ℕ) : ℚ) ≤ _
    simp only [List.length_append,List.length_replicate,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith
end HYM072
