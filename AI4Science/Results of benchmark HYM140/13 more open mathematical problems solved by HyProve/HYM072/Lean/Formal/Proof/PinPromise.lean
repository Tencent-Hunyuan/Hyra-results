import Formal.PinPromise
import Formal.Proof.PositiveWireReduction
import Formal.Proof.AssemblySize
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding WeightSummary PinArithmetic WeightedRecords Polynomial

private theorem ls_count (z : WeightedWire) : numActive z≤ inputSize z := by
  have h := (weighted_raw_counts _ z (decode_written weighted_codec _)).2
  change z.2.1.length+z.2.2.1.length≤ inputSize z at h
  have l : numActive z≤z.2.1.length := by simpa [numActive,singles,fieldsIn,liftedSingles] using List.length_filter_le active (fieldsIn z)
  omega

theorem pin_budget (z : WeightedWire) (P : Polynomial ℕ) (g : 0<WeightSummary.gap z)
    (inv : 1/WeightSummary.gap z≤P.eval (inputSize z)) :
    let L := P.eval (inputSize z)
    let U := (pinBound P).eval (inputSize z)
    2*L≤U ∧ weightAt z L≤U := by
  let N := inputSize z; let m := numActive z; let l := P.eval N; let d := WeightSummary.gap z
  have mN : m≤N := ls_count _
  have eval : (pinBound P).eval N=8*(N+1)*(l+1)^3 := by simp [pinBound,l]
  have first : 2*l≤8*(N+1)*(l+1)^3 := by
    calc
      2*l ≤ 8*(N+1)*(l+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (l*l*l),Nat.zero_le (l*l)])
  refine ⟨eval ▸ first,?_⟩
  change commonPinWeight m (5/4*(l:ℚ)) (d/8)≤(pinBound P).eval N
  rw [eval,commonPinWeight,Nat.ceil_le]
  have inv' : 1/d≤(l:ℚ) := inv
  have pos : 0<d := g
  have eq : (((4/5:ℚ)^2*m*(5/4*l)^2/(d/8)+(6/5)*(5/4*l))/(2*(5/4)))=
      (16/5)*(m*l^2*(1/d))+(3/5)*l := by ring
  rw [eq]; push_cast
  have product : (m:ℚ)*l^2*(1/d)≤(N:ℚ)*l^2*l := by gcongr <;> exact_mod_cast mN
  have slack : (0:ℚ)≤(N:ℚ)*l^3 := by positivity
  nlinarith [Nat.cast_nonneg (α:=ℚ) N,Nat.cast_nonneg (α:=ℚ) l,
    show (0:ℚ)≤(N:ℚ)*l^2 by positivity,show (0:ℚ)≤(N:ℚ)*l by positivity,show (0:ℚ)≤(l:ℚ)^3 by positivity]

theorem pin_length_nondecreasing (z : WeightedWire) (L : ℕ) : inputSize z≤ inputSize (encodedOutput z L) := by
  by_cases m : numActive z=0
  · simp [encodedOutput,m]
  have nodes := (weighted_raw_counts _ (encodedOutput z L) (decode_written weighted_codec _)).1
  change (encodedOutput z L).1≤ inputSize (encodedOutput z L) at nodes
  simp only [encodedOutput,if_neg m] at nodes ⊢; omega

private theorem source_of_active (z : WeightedWire) (e : Entry) (h : e∈singles (fieldsIn z)) : (e.1,e.2.1)∈z.2.1 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1; exact hq

private theorem label_caps (z : WeightedWire) (L U : ℕ)
    (us : ∀ e∈z.2.1,e.2<z.1) (es : ∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2)
    (fs : coefficientCap L z.2.1) (bs : coefficientCap L z.2.2.1) (big : 2*L≤U) (pin : weightAt z L≤U) :
    let w := encodedOutput z L
    (∀ e∈w.2.1,e.2<w.1 ∧ 0≤e.1.value ∧ e.1.value≤U) ∧
    (∀ e∈w.2.2.1,e.2.1<w.1 ∧ e.2.2<w.1 ∧ e.2.1≠e.2.2 ∧ 0≤e.1.value ∧ e.1.value≤U) := by
  have le : (L:ℚ)≤U := by exact_mod_cast (show L≤U by omega)
  have double : 2*(L:ℚ)≤U := by exact_mod_cast big
  by_cases m : numActive z=0
  · simp only [encodedOutput,if_pos m]
    exact ⟨fun e h => ⟨us _ h,(fs _ h).1,(fs _ h).2.trans le⟩,
      fun e h => ⟨(es _ h).1,(es _ h).2.1,(es _ h).2.2,(bs _ h).1,(bs _ h).2.trans le⟩⟩
  simp only [encodedOutput,if_neg m]
  constructor
  · intro e mem
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp left
      have orig := source_of_active z v hv
      have u := us _ orig
      exact ⟨by dsimp only at u ⊢; omega,(fs _ orig).1,(fs _ orig).2.trans le⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp right; have range := List.mem_range.mp hj
      have val : (integerField (weightAt z L)).value=weightAt z L := by simp [integerField,Fraction.value]
      simp only [val]
      exact ⟨by omega,by positivity,by exact_mod_cast pin⟩
  · intro e mem
    rcases List.mem_append.mp mem with old|new
    · obtain ⟨l,r,ne⟩ := es _ old
      exact ⟨by omega,by omega,ne,(bs _ old).1,(bs _ old).2.trans le⟩
    · rw [crossBonds,List.mapIdx_eq_zipIdx_map] at new
      obtain ⟨⟨x,i⟩,hm,rfl⟩ := List.mem_map.mp new
      have range : i<numActive z := (List.mem_zipIdx' hm).1
      have orig := source_of_active z x (List.fst_mem_of_mem_zipIdx hm)
      have u : x.2.1<z.1 := us _ orig
      obtain ⟨pw,cap⟩ := fs _ orig
      change _ ∧ _ ∧ _ ∧ 0≤(scaledFraction x.1).value ∧ (scaledFraction x.1).value≤_
      rw [scaled_fraction_value]
      exact ⟨by change x.2.1<_; omega,by change z.1+i<_; omega,by change x.2.1≠z.1+i; omega,by linarith,by linarith⟩

theorem pin_target_promise (P : Polynomial ℕ) (z : WeightedWire)
    (h : WeightedPromise (evalReal P) (evalReal P) (inputSize z) z) :
    let w := compiledWire P z
    WeightedPromise (evalReal (pinBound P)) (evalReal (pinBound P)) (inputSize w) w := by
  let N := inputSize z; let L := P.eval N; let w := compiledWire P z
  let U := (pinBound P).eval (inputSize w)
  obtain ⟨lp,g,fields,bonds⟩ := h
  have lpos : 0<(L:ℝ) := lp
  change 1/(L:ℝ)≤(↑(WeightSummary.gap z):ℝ) at g
  have g' : 1/(L:ℚ)≤WeightSummary.gap z := (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using g)
  have gp : 0<WeightSummary.gap z := lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast lpos)) g'
  have inv : 1/WeightSummary.gap z≤L := by
    apply (div_le_iff₀ gp).mpr; simpa [mul_comm] using (div_le_iff₀ (by exact_mod_cast lpos : 0<(L:ℚ))).mp g'
  have ls (e) (h : e∈z.2.1) := fields e.1 e.2 h
  have ps (e) (h : e∈z.2.2.1) := bonds e.1 e.2.1 e.2.2 h
  have us := fun e h => (ls e h).1
  have es := fun e h => And.intro (ps e h).1 (And.intro (ps e h).2.1 (ps e h).2.2.1)
  have fs : coefficientCap L z.2.1 := fun e h => ⟨(ls e h).2.1,by exact_mod_cast (show (e.1.value:ℝ)≤(L:ℝ) from (ls e h).2.2)⟩
  have bs : coefficientCap L z.2.2.1 := fun e h => ⟨(ps e h).2.2.2.1,by exact_mod_cast (show (e.1.value:ℝ)≤(L:ℝ) from (ps e h).2.2.2.2)⟩
  obtain ⟨big,pin⟩ := pin_budget z P gp inv
  have grow : (pinBound P).eval N≤U := nat_poly_mono _ (pin_length_nondecreasing z L)
  have hu : 2*L≤U := big.trans grow
  obtain ⟨sf,pb⟩ := label_caps z L U us es fs bs hu (pin.trans grow)
  have spec := (raw_pin_energy z L (sub_pos.mp gp) us es fs bs).2.2.2.1
  change 3/4*WeightSummary.gap z≤WeightSummary.gap w at spec
  have hp : 0<(L:ℚ) := by exact_mod_cast lpos
  have ur : 2*(L:ℚ)≤U := by exact_mod_cast hu
  have upos : 0<(U:ℚ) := by linarith
  have invU := one_div_le_one_div_of_le (by positivity : 0<2*(L:ℚ)) ur
  have gap : 1/(U:ℚ)≤WeightSummary.gap w := by
    have eq : 1/(2*(L:ℚ))=(1/2)*(1/L) := by ring
    rw [eq] at invU; linarith
  refine ⟨show 0<(U:ℝ) by exact_mod_cast upos,show 1/(U:ℝ)≤(↑(WeightSummary.gap w):ℝ) by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr gap,?_,?_⟩
  · intro q u mem; obtain ⟨v,lo,hi⟩ := sf (q,u) mem; exact ⟨v,lo,show (q.value:ℝ)≤(U:ℝ) by exact_mod_cast hi⟩
  · intro q u v mem; obtain ⟨i,j,ne,lo,hi⟩ := pb (q,u,v) mem; exact ⟨i,j,ne,lo,show (q.value:ℝ)≤(U:ℝ) by exact_mod_cast hi⟩
end HYM072.PinRows
