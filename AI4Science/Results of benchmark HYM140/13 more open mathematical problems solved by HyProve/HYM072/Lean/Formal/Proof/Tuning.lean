import Formal.Tuning
import Formal.Proof.Port
import Mathlib.Tactic
namespace HYM072

theorem positive_grid (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (hd : 0 < d) :
    ∃ a : ℕ, 0 < a ∧ x ≤ a/d ∧ (a:ℝ)/d ≤ x+1/d := by
  use ⌊x*d⌋₊+1
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨by omega, ?_, ?_⟩
  · rw [le_div_iff₀ hd',Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ hd',Nat.cast_add_one,add_mul,div_mul_cancel₀ _ hd'.ne']
    linarith [Nat.floor_le (show 0 ≤ x*d by positivity)]

theorem axial_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 11) :
    |axialField y-axialField x| ≤ 270*(y-x) := by
  have xden : 0 < 1+x^2 := by positivity
  have yden : 0 < 1+y^2 := by positivity
  have h : axialField y-axialField x =
      (y-x)*(x*y-1-25/4*(x+y))/((1+x^2)*(1+y^2)) := by
    unfold axialField; field_simp; ring
  have hp : 0 ≤ x*y := mul_nonneg hx (hx.trans hy)
  have hm : x*y ≤ 121 := (mul_le_mul (hy.trans hz) hz (hx.trans hy) (by norm_num)).trans_eq (by norm_num)
  have hh : |x*y-1-25/4*(x+y)| ≤ 270 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [h,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hy),abs_of_pos (mul_pos xden yden)]
  apply (div_le_iff₀ (mul_pos xden yden)).mpr
  calc
    _ ≤ (y-x)*270 := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hy)
    _ = (270*(y-x))*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le
      (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg y])) (by linarith)

theorem axial_dyadic_grid (r : ℝ) (lo : -9/2 ≤ r) (hi : r ≤ 1) (k : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 11*2^k ∧ |axialField (a/(2:ℝ)^k)-r| ≤ 270/(2:ℝ)^k := by
  let d := 2^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have one : 1/(d:ℝ) ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hd)
  obtain ⟨x,⟨h0,h10⟩,hr⟩ := axial_tunable r lo hi
  obtain ⟨a,ha,hay,hy⟩ := positive_grid x h0 d hd
  have h11 : (a:ℝ)/d ≤ 11 := by linarith
  refine ⟨a,ha,?_,?_⟩
  · exact_mod_cast (div_le_iff₀ hd').mp h11
  · have hb := axial_lipschitz h0 hay h11
    have hc : |axialField (a/d)-r| ≤ 270/(d:ℝ) := by rw [← hr,show 270/(d:ℝ) = 270*(1/d) by ring]; linarith
    simpa [d] using hc

theorem transverse_dyadic_grid (θ : ℝ) (lo : 0 ≤ θ) (hi : θ ≤ 1) (k : ℕ) :
    ∃ a : ℕ, 0 < a ∧ a ≤ (2^k)^2+1 ∧ |transverse (a/(2:ℝ)^k)-θ| ≤ 2/(2:ℝ)^k := by
  let d := 2^k
  have hd : 0 < d := by dsimp [d]; positivity
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have dn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : transverse d ≤ 1/d := by
    unfold transverse
    apply one_div_le_one_div_of_le dp
    nlinarith [sq_nonneg ((d:ℝ)-1/2)]
  let z := max θ (transverse d)
  have hz : z ∈ Set.Icc (transverse d) (transverse 0) := by
    refine ⟨le_max_right ..,max_le ?_ ?_⟩
    · simpa [transverse] using hi
    · calc transverse d ≤ 1/d := hd1
           _ ≤ 1 := (div_le_one dp).mpr dn
           _ = transverse 0 := by norm_num [transverse]
  have hc : Continuous transverse := by unfold transverse; fun_prop (disch := (intro x; positivity))
  obtain ⟨x,⟨hx,hxd⟩,hval⟩ := intermediate_value_Icc' dp.le hc.continuousOn hz
  obtain ⟨a,ha,hax,hay⟩ := positive_grid x hx d hd
  have loss := transverse_lipschitz hx hax
  have dist : |transverse ((a:ℝ)/d)-θ| ≤ 2/d := by
    have hzz : θ ≤ z := le_max_left .. 
    have hz' : z ≤ θ+1/d := max_le (by linarith [one_div_pos.mpr dp]) (by linarith)
    rw [show 2/(d:ℝ) = 2*(1/d) by ring]
    apply abs_le.mpr; constructor <;> linarith [loss.1,loss.2,one_div_pos.mpr dp]
  refine ⟨a,ha,?_,by simpa [d] using dist⟩
  have ay : (a:ℝ)/d ≤ d+1/d := by linarith
  rw [div_le_iff₀ dp,add_mul,div_mul_cancel₀ _ dp.ne',← sq] at ay
  exact_mod_cast ay

theorem gridSearch_correct (f : ℚ → ℚ) (r e : ℚ) (d n : ℕ)
    (h : ∃ a ≤ n, 0 < a ∧ |f ((a:ℚ)/d)-r| ≤ e) :
    ∃ a, gridSearch f r e d n = some a ∧ a ≤ n ∧ 0 < a ∧ |f ((a:ℚ)/d)-r| ≤ e := by
  obtain ⟨a,han,ha⟩ := h
  have hm : a ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  unfold gridSearch
  cases eq : (List.range (n+1)).find? _ with
  | none =>
    have ht := List.find?_eq_none.mp eq a hm
    simp [ha] at ht
  | some v =>
    refine ⟨v,rfl,?_,?_⟩
    · have := List.mem_range.mp (List.mem_of_find?_eq_some eq)
      omega
    · simpa using List.find?_some eq
end HYM072
