import Formal.LocalRounding
import Formal.Proof.LocalRounding
import Formal.Proof.LocalAcceptance
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem selected_substochastic (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (Λ : ℚ)
    (positive : 0≤Λ) (scale : 32*Λ≤(2:ℚ)^r)
    (mid : |valueDyadic v t|≤129/128*Λ) (symm : ∀ a b, H a b=H b a)
    (columns : ∀ b, (M:ℚ)*∑ a,|valueDyadic u (H a b)|≤Λ)
    (off : ∀ a b, a≠b → H a b≤0) :
    let B := selectLocal M r u v t H
    (∀ a b, B a b=B b a) ∧ (∀ a b, 0≤B a b) ∧ (∀ b, ∑ a,B a b≤1) := by
  let Γ := (2:ℚ)^r
  let x := valueDyadic v t
  let h := fun a b => valueDyadic u (H a b)
  have gp : 0<Γ := by dsimp [Γ]; positivity
  have dn (a b : Fin 4) : (M:ℚ)*|h a b|≤Λ :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => abs_nonneg (h i b)) (Finset.mem_univ a)) (by positivity : (0:ℚ)≤M)).trans (columns b)
  have m : -129/128*Λ≤x ∧ x≤129/128*Λ := by simpa only [neg_div,neg_mul] using abs_le.mp mid
  refine ⟨?_,?_,?_⟩
  · intro a b; simp [selectLocal,symm a b,eq_comm]
  · intro a b
    by_cases ab : a=b
    · change 0 ≤ (if a=b then 1/2+x/Γ else 0)-(M:ℚ)*h a b/Γ
      rw [if_pos ab]
      have hb := (mul_le_mul_of_nonneg_left (le_abs_self (h a b)) (Nat.cast_nonneg M)).trans (dn a b)
      change 32*Λ≤Γ at scale
      field_simp
      linarith only [m.1,hb,scale,positive]
    · have sign : h a b≤0 := by
        have neg : (H a b:ℚ)≤0 := by exact_mod_cast off a b ab
        exact div_nonpos_of_nonpos_of_nonneg neg (by positivity)
      change 0≤(if a=b then _ else 0)-(M:ℚ)*h a b/Γ
      simp only [ab,ite_false,zero_sub,neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) sign) gp.le
  · intro b
    have d : ∑ a : Fin 4, (if a=b then (1/2+x/Γ:ℚ) else 0) = 1/2+x/Γ := by simp
    have lb : -(M:ℚ)*(∑ a,h a b)≤Λ := by
      have point (a : Fin 4) : -h a b≤|h a b| := neg_le_abs _
      have sum := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset (Fin 4))) => point a)
      have le := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α:=ℚ) M)
      rw [Finset.sum_neg_distrib] at le
      exact (by simpa [neg_mul] using le : -(M:ℚ)*(∑ a,h a b)≤(M:ℚ)*∑ a,|h a b|).trans (columns b)
    change (∑ a : Fin 4, ((if a=b then 1/2+x/Γ else 0)-(M:ℚ)*h a b/Γ))≤1
    rw [Finset.sum_sub_distrib,d,← Finset.sum_div,← Finset.mul_sum]
    change 32*Λ≤Γ at scale
    field_simp
    linarith only [m.2,lb,scale,positive]

theorem selected_coin_table (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (Λ : ℚ)
    (positive : 0≤Λ) (scale : 32*Λ≤(2:ℚ)^r)
    (mid : |valueDyadic v t|≤129/128*Λ) (symm : ∀ a b, H a b=H b a)
    (columns : ∀ b, (M:ℚ)*∑ a,|valueDyadic u (H a b)|≤Λ)
    (off : ∀ a b, a≠b → H a b≤0) :
    let B := selectLocal M r u v t H
    let R := coinPrecision r u v
    ∃ T, checkedCoins B R=some T ∧ ∀ a b, (T.count a b:ℚ)/2^R=B a b := by
  let B := selectLocal M r u v t H
  let R := coinPrecision r u v
  let z := selectNumerator M r u v t H
  obtain ⟨bs,nn,cs⟩ := selected_substochastic M r u v t H Λ positive scale mid symm columns off
  have num (a b : Fin 4) : (2:ℚ)^R*B a b=z a b := (scaled_local_integer M r u v t H a b).1
  have zn (a b : Fin 4) : 0≤z a b := by
    have h : (0:ℚ)≤z a b := (num a b) ▸ mul_nonneg (by positivity) (nn a b)
    exact_mod_cast h
  have cast (a b : Fin 4) : ((z a b).toNat:ℚ)=z a b := by exact_mod_cast Int.toNat_of_nonneg (zn a b)
  apply dyadic_coin_table B R bs cs (fun a b => ⟨(z a b).toNat,(num a b).trans (cast a b).symm⟩)
  intro a
  have eq : matrixCoins B R a a=(z a a).toNat := by simp only [matrixCoins,num,← cast a a,Nat.floor_natCast]
  rw [eq,Nat.even_iff]
  have ev := Int.even_iff.mp (scaled_local_integer M r u v t H a a).2
  change z a a % 2=0 at ev
  have castZ := Int.toNat_of_nonneg (zn a a)
  omega

theorem idle_coin_table (r u v : ℕ) :
    let R := coinPrecision r u v
    ∃ T, checkedCoins idleLocal R=some T ∧ ∀ a b, (T.count a b:ℚ)/2^R=idleLocal a b := by
  let R := coinPrecision r u v
  let k := r+max u v
  have er : R=k+2 := by dsimp [R,k,coinPrecision]; omega
  have eq (a b : Fin 4) : (2:ℚ)^R*idleLocal a b=↑(if a=b then 2^k*2 else 0 : ℕ) := by
    unfold idleLocal; rw [er,pow_add]; split_ifs <;> push_cast <;> ring
  apply dyadic_coin_table idleLocal R (fun a b => by simp [idleLocal,eq_comm])
    (fun b => by simp [idleLocal]; norm_num) (fun a b => ⟨_,eq a b⟩)
  intro a; simp only [matrixCoins,eq,ite_true,Nat.floor_natCast]
  exact ⟨2^k,by omega⟩
end HYM072
