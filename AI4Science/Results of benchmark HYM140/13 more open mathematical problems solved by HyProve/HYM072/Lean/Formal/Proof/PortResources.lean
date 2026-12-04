import Formal.PortResources
import Formal.Proof.PortConstruction
import Mathlib.Tactic
namespace HYM072

theorem port_lists_budget (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (hx : s.xNum ≤ s.den^2+1) (hz : s.zNum ≤ 11*s.den)
    (hp : s.plus≤84) (hm : s.minus≤18) :
    let L := portLists s (2^(k+7))
    L.transverse.length+L.positive.length+L.negative.length ≤ portListBudget (2^k) := by
  let d := s.den
  let e : ℕ := 2^(k+7)
  let a := d^2+1+11*d
  let h := 4*e*(a^2+d^2)+6*e*d*a
  have bx : s.xNum ≤ a := by dsimp [a,d]; omega
  have bz : s.zNum ≤ a := by dsimp [a,d]; omega
  have both : s.xNum+s.zNum ≤ a := Nat.add_le_add hx hz
  have bound (n : ℕ) (hn : n≤a) : (pinZCount n d e).natAbs ≤ h := by
    have h₀ := (dyadic_pin_resources n (k+9) k).2.2
    rw [← den] at h₀
    apply h₀.trans
    dsimp only [h,d,e] at *
    gcongr
  have A := port_list_sizes s e
  dsimp only at A
  have p₁ := bound s.xNum bx
  have p₂ := bound s.zNum bz
  have cost := Nat.mul_le_mul_left (2*e*d) both
  have size : (portLists s e).transverse.length+(portLists s e).positive.length+(portLists s e).negative.length ≤ 2*e*d*a+102+32*h := by
    change (portLists s e).transverse.length+(portLists s e).positive.length+(portLists s e).negative.length ≤ _
    dsimp only [d] at cost p₁ p₂ ⊢
    omega
  have dd : d=512*2^k := by dsimp [d]; rw [den,pow_add]; ring
  have ee : e=128*2^k := by dsimp [e]; rw [pow_add]; ring
  change (portLists s e).transverse.length+(portLists s e).positive.length+(portLists s e).negative.length ≤ _
  simpa only [portListBudget,h,a,dd,ee] using size

theorem port_scale_budget (L : PortLists) (b : ℕ) (hb : 0<b)
    (hs : L.transverse.length+L.positive.length+L.negative.length≤portListBudget b) :
    portGraphScale L (1/(b:ℚ)) ≤ portScaleBudget b := by
  let a := L.transverse.length
  let p := L.positive.length
  let n := L.negative.length
  have hab : 0 ≤ (a:ℚ) := Nat.cast_nonneg _
  have hpb : 0 ≤ (p:ℚ) := Nat.cast_nonneg _
  have hnb : 0 ≤ (n:ℚ) := Nat.cast_nonneg _
  have hsum : (a:ℚ)+p+n ≤ (portListBudget b:ℚ) := by exact_mod_cast hs
  have hprod := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℚ) b)
  have bpos : 0 < (b:ℚ) := by exact_mod_cast hb
  unfold portGraphScale mixedPinScale
  apply Nat.ceil_le.mpr
  change (-((9/2:ℚ)+(-11/2))*(↑(a+p+n):ℚ)+_+_+(p:ℚ)/(1/(b:ℚ))+1)/_ ≤ _
  norm_num [portScaleBudget,abs_of_nonneg (show (0:ℚ)≤a*(3/4)+p*((3/4+3/4+9/2+(-11/2))/2)+n*(9/2) by
    norm_num; positivity)]
  dsimp only [a,p,n] at *
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0≤(a:ℚ)+n) bpos.le]

theorem calibrated_port_graph_size (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (hx : s.xNum ≤ s.den^2+1) (hz : s.zNum ≤ 11*s.den) (hp : s.plus≤84) (hm : s.minus≤18) :
    (assemblePort s k).fresh ≤ portVertexBudget (2^k) ∧
    (assemblePort s k).graph.edges.card ≤ portEdgeBudget (2^k) := by
  let L := portLists s (2^(k+7))
  let S := portGraphScale L (1/(2:ℚ)^k)
  let b : ℕ := 2^k
  have hs := port_lists_budget s k den hx hz hp hm
  have hS : S ≤ portScaleBudget b := by
    simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using port_scale_budget L b (by dsimp [b]; positivity) hs
  have counts := assembled_port_counts s k
  dsimp only at counts
  constructor
  · rw [counts.1]
    change 2+2*S+_ ≤ 2+2*portScaleBudget b+portListBudget b
    gcongr
  · rw [counts.2]
    change S^2+S*(L.transverse.length+L.positive.length+L.negative.length)+_+2 ≤
      (portScaleBudget b)^2+portScaleBudget b*portListBudget b+portListBudget b+2
    gcongr
end HYM072
