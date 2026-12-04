import Formal.RationalMaps
import Formal.Proof.GraphFields
import Formal.Proof.PortArithmeticWords
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding BitArithmetic
variable {A : Format} {f g : A.Val→ℚ}

theorem rational_nat {k : A.Val→ℕ} (K : Maps A natural k) : RatMap A (fun x => k x) := by
  exact ⟨k,fun _ => 0,fun _ => 1,K,constant A natural 0,constant A natural 1,by simp⟩

theorem rational_fraction {q : A.Val→Fraction} (Q : Maps A fractionFormat q) : RatMap A (fun x => (q x).value) := by
  have sg := compose Q fraction_fields.1
  have num := compose Q fraction_fields.2.1
  have den := compose Q fraction_fields.2.2
  refine ⟨_,_,_,choose sg (constant A natural 0) num,choose sg num (constant A natural 0),den,?_⟩
  intro x; refine ⟨(q x).positive,?_⟩
  cases h : (q x).negative <;> simp [Function.comp_def,h,Fraction.value]

theorem rational_constant (v : ℚ) : RatMap A (fun _ => v) := by
  have r := rational_fraction (constant A fractionFormat (fractionOf v))
  simpa only [fractionOf_value] using r

theorem rational_neg (F : RatMap A f) : RatMap A (fun x => -f x) := by
  obtain ⟨p,n,d,P,N,D,h⟩ := F
  exact ⟨n,p,d,N,P,D,fun x => ⟨(h x).1,by dsimp only; rw [←(h x).2,←neg_div]; ring⟩⟩

theorem rational_add (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x+g x) := by
  obtain ⟨p,n,d,P,N,D,h⟩ := F; obtain ⟨a,b,c,U,V,W,k⟩ := G
  refine ⟨_,_,_,add_map (mul_map P W) (mul_map U D),add_map (mul_map N W) (mul_map V D),mul_map D W,?_⟩
  intro x; refine ⟨Nat.mul_pos (h x).1 (k x).1,?_⟩
  dsimp only
  rw [←(h x).2,←(k x).2]
  push_cast; field_simp [Nat.ne_of_gt (h x).1,Nat.ne_of_gt (k x).1]; ring

theorem rational_mul (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x*g x) := by
  obtain ⟨p,n,d,P,N,D,h⟩ := F; obtain ⟨a,b,c,U,V,W,k⟩ := G
  refine ⟨_,_,_,add_map (mul_map P U) (mul_map N V),add_map (mul_map P V) (mul_map N U),mul_map D W,?_⟩
  intro x; refine ⟨Nat.mul_pos (h x).1 (k x).1,?_⟩
  dsimp only
  rw [←(h x).2,←(k x).2,div_mul_div_comm]; push_cast; ring

private def rawRatio : RatioExpr (Fin 3) := ⟨.input 0,.input 1,.input 2⟩

private theorem ratio_variables (F : RatMap A f) : ∃ v : Fin 3→A.Val→ℕ,(∀ i,Maps A natural (v i)) ∧
    ∀ x,0<rawRatio.den.eval (fun i => v i x) ∧ rawRatio.eval (fun i => v i x)=f x := by
  obtain ⟨p,n,d,P,N,D,h⟩ := F
  let v : Fin 3→A.Val→ℕ := ![p,n,d]
  exact ⟨v,by intro i; fin_cases i <;> first | exact P | exact N | exact D,h⟩

theorem rational_inv (F : RatMap A f) : RatMap A (fun x => (f x)⁻¹) := by
  obtain ⟨v,V,h⟩ := ratio_variables F
  let r := rawRatio.reciprocal
  refine ⟨_,_,_,eval_word r.pos v V,eval_word r.neg v V,eval_word r.den v V,?_⟩
  intro x
  change 0<rawRatio.reciprocal.den.eval _ ∧ rawRatio.reciprocal.eval _=(f x)⁻¹
  rw [←(h x).2]
  exact reciprocal_words _ _ (h x).1

theorem rational_ceil (F : RatMap A f) : Maps A natural (fun x => ⌈f x⌉₊) := by
  obtain ⟨v,V,h⟩ := ratio_variables F
  convert eval_word rawRatio.ceilWord v V using 1
  funext x; rw [ceiling_words rawRatio _ (h x).1,(h x).2]

theorem rational_floor (F : RatMap A f) : Maps A natural (fun x => ⌊f x⌋₊) := by
  obtain ⟨p,n,d,P,N,D,h⟩ := F
  convert div_map (sub_map P N) D using 1
  funext x; rw [←(h x).2]
  by_cases l : n x≤p x
  · rw [←Nat.cast_sub l,Nat.floor_div_eq_div]
  · have le : (p x:ℚ)≤n x := by exact_mod_cast (Nat.le_of_not_ge l)
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (by positivity)),Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]

theorem rational_less (F : RatMap A f) (G : RatMap A g) : Maps A bit (fun x => decide (f x<g x)) := by
  obtain ⟨p,n,d,P,N,D,h⟩ := rational_add G (rational_neg F)
  convert less N P using 1
  funext x
  have pos : (0:ℚ)<d x := by exact_mod_cast (h x).1
  apply decide_eq_decide.mpr
  calc f x<g x ↔ 0<g x+ -f x := by rw [←sub_eq_add_neg,sub_pos]
       _ ↔ 0<((p x:ℚ)-n x)/d x := by rw [(h x).2]
       _ ↔ n x<p x := by rw [div_pos_iff_of_pos_right pos,sub_pos]; norm_cast

theorem rational_choose {b : A.Val→Bool} (B : Maps A bit b) (F : RatMap A f) (G : RatMap A g) :
    RatMap A (fun x => if b x then f x else g x) := by
  obtain ⟨p,n,d,P,N,D,h⟩ := F; obtain ⟨a,c,e,U,V,W,k⟩ := G
  refine ⟨_,_,_,choose B P U,choose B N V,choose B D W,?_⟩
  intro x; cases eq : b x <;> simp [eq,h,k]

end HYM072.PolynomialMaps
