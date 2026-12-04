import Formal.IsingMediator
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder

theorem ising_fibre_floor (f d : ℝ) (hf : 0≤f) (hd : 1≤d) (a b : Bool) :
    let t := isingSign a b
    (isingFibre f d t-isingFloor f d t • 1).PosSemidef ∧
    isingFibre f d t *ᵥ (fun x => (isingAmplitude d t x:ℂ)) =
      (isingFloor f d t:ℂ) • (fun x => (isingAmplitude d t x:ℂ)) ∧
    isingFloor f d t= -(f*d^2)-f*spinSign a*spinSign b := by
  let t := isingSign a b
  let u : Bool→ℂ := fun i => (if i then -1 else 1)*(if a=b then ((d+t*spinSign i:ℝ):ℂ) else 1)
  let c := if a=b then f else f*(d^2-1)
  have nn : 0≤c := by dsimp [c]; split <;> nlinarith [mul_nonneg hf (show 0≤d^2-1 by nlinarith)]
  have form : isingFibre f d t-isingFloor f d t • 1 = c • vecMulVec u (star u) := by
    ext i j
    cases a <;> cases b <;> cases i <;> cases j <;>
      norm_num [isingFibre,isingFloor,t,isingSign,spinSign,u,c,one_apply,vecMulVec,Complex.real_smul,map_ofNat] <;> ring
  refine ⟨form ▸ (posSemidef_vecMulVec_self_star u).smul nn,?_,?_⟩
  · ext i
    change (∑ j, isingFibre f d t i j*(isingAmplitude d t j:ℂ))= (isingFloor f d t:ℂ)*(isingAmplitude d t i:ℂ)
    cases a <;> cases b <;> cases i <;>
      norm_num [Fintype.sum_bool,t,isingFibre,isingFloor,isingSign,spinSign,isingAmplitude,div_eq_mul_inv] <;> ring
  · cases a <;> cases b <;> norm_num [isingFloor,isingSign,spinSign] <;> ring

theorem ising_amplitude_overlap (d t u : ℝ) (hd : 1≤d) (ht : |t|≤1) (hu : |u|≤1) :
    let inner := ∑ b : Bool, isingAmplitude d t b*isingAmplitude d u b
    (d^2-1)/(d^2+1) ≤ inner ∧ inner≤1 ∧ (t=u → inner=1) := by
  let a := Real.sqrt (d^2+t^2)
  let b := Real.sqrt (d^2+u^2)
  let h := Real.sqrt 2
  have aa : a^2=d^2+t^2 := Real.sq_sqrt (by positivity)
  have bb : b^2=d^2+u^2 := Real.sq_sqrt (by positivity)
  have hh : h^2=2 := Real.sq_sqrt (by norm_num)
  have ap : 0<a := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t])
  have bp : 0<b := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u])
  have hp : 0<h := Real.sqrt_pos.mpr (by norm_num)
  have ip : (∑ z : Bool, isingAmplitude d t z*isingAmplitude d u z)=(d^2+t*u)/(a*b) := by
    rw [Fintype.sum_bool]; simp only [isingAmplitude,spinSign,ite_true,Bool.false_eq_true,ite_false,mul_neg_one,mul_one,sub_neg_eq_add]; change (d+t)/(h*a)*((d+u)/(h*b))+(d-t)/(h*a)*((d-u)/(h*b))=_
    field_simp; linear_combination -(d^2+t*u)*(hh)
  rw [ip]
  have tu : |t*u|≤1 := by rw [abs_mul]; simpa using mul_le_mul ht hu (abs_nonneg _) zero_le_one
  have t2 : t^2≤1 := by nlinarith [sq_abs t, mul_le_mul ht ht (abs_nonneg _) zero_le_one]
  have u2 : u^2≤1 := by nlinarith [sq_abs u, mul_le_mul hu hu (abs_nonneg _) zero_le_one]
  have ab : a*b≤d^2+1 := by nlinarith only [sq_nonneg (a-b),aa,bb,t2,u2]
  have num : d^2-1≤d^2+t*u := by linarith [(abs_le.mp tu).1]
  have pos : 0≤d^2-1 := by nlinarith
  have den := mul_pos ap bp
  refine ⟨(div_le_div_of_nonneg_left pos den ab).trans ((div_le_div_iff_of_pos_right den).mpr num),?_,?_⟩
  · apply (div_le_one₀ den).mpr
    have prod : (a*b)^2=(d^2+t^2)*(d^2+u^2) := by rw [mul_pow,aa,bb]
    nlinarith [sq_nonneg (d*(t-u)), sq_nonneg (a*b-(d^2+t*u))]
  · intro eq; subst u
    change (d^2+t*t)/(a*a)=1
    apply (div_eq_one_iff_eq (by positivity)).mpr
    nlinarith
end HYM072
