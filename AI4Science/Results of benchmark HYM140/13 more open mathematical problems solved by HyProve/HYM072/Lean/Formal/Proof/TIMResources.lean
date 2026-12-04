import Formal.TIMResources
import Formal.Proof.TIMPromise
import Mathlib.Tactic
namespace HYM072
private theorem mass_le {n : ℕ} (p : PauliListing n) (B : ℚ)
    (hf : ∀ z∈p.fields,|z.1|≤B) (hz : ∀ z∈p.bonds,|z.1|≤B) :
    isingBudget p≤((p.fields.length+p.bonds.length:ℕ):ℚ)*B := by
  have sum {I : Type} (l : List (ℚ×I)) (h : ∀ z∈l,|z.1|≤B) :
      (l.map (fun z => |z.1|)).sum≤l.length*B := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have a := h x (by simp)
      have b := ih (fun v hv => h v (by simp [hv]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
  unfold isingBudget; push_cast; linarith [sum _ hf,sum _ hz]

theorem mediator_scale_resource {n : ℕ} (p : PauliListing n) (g : ℚ) (A : ℕ) (hg : 0<g)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (ginv : 1/g≤A)
    (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A) :
    signedScale p.bonds.length (isingBudget p) g≤mediatorScaleBound A := by
  have h := mass_le p A hf hz
  have cnt : ((p.fields.length+p.bonds.length:ℕ):ℚ)≤2*A := by exact_mod_cast (show p.fields.length+p.bonds.length≤2*A by omega)
  have mass := h.trans (mul_le_mul_of_nonneg_right cnt (Nat.cast_nonneg _))
  have nonneg := (pauli_coefficient_bound p).1
  have cp : (p.bonds.length:ℚ)≤A := by exact_mod_cast m
  have bound : 8*p.bonds.length*isingBudget p*(1/g)≤(8*(A:ℚ)*(2*A*A))*(A:ℚ) := by gcongr
  unfold signedScale mediatorScaleBound; apply max_le (by omega) (Nat.ceil_le.mpr ?_)
  push_cast; rw [div_eq_mul_inv] at *; linarith only [bound,show 0≤(1:ℚ) by decide]

theorem mediator_listing_resources {n : ℕ} (p : PauliListing n) (d A : ℕ) (dpos : 1≤d) (ds : d≤mediatorScaleBound A)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A) :
    let y := antiferroListing p d
    y.fields.length≤2*A ∧ y.bonds.length≤3*A ∧ isingBudget y≤mediatorMassBound A := by
  let D := mediatorScaleBound A
  let B := mediatorCoefficientBound A
  have leD : (d:ℚ)≤D := by exact_mod_cast ds
  have hd : (1:ℚ)≤d := by exact_mod_cast dpos
  have hD : (1:ℚ)≤D := hd.trans leD
  have sq : (d:ℚ)^2≤(D+1:ℚ)^2 := by gcongr <;> linarith
  have unit : (1:ℚ)≤(D+1:ℚ)^2 := by nlinarith
  have simple : (A:ℚ)≤B := by dsimp [B,mediatorCoefficientBound]; push_cast; simpa using mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg (α:=ℚ) A)
  have negW (i : Fin p.bonds.length) : 0≤negativeWeight p i ∧ negativeWeight p i≤A := by
    have h := hz _ (p.bonds.get_mem i)
    exact ⟨le_max_right ..,max_le ((neg_le_abs _).trans h) (Nat.cast_nonneg _)⟩
  have mc (i : Fin p.bonds.length) : |isingCoupling (negativeWeight p i) d|≤B := by
    rw [isingCoupling,abs_of_nonneg (mul_nonneg (negW i).1 (Nat.cast_nonneg _))]
    change _≤((A*(mediatorScaleBound A+1)^2:ℕ):ℚ); push_cast; apply mul_le_mul (negW i).2 _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    change (d:ℚ)≤(D+1:ℚ)^2; nlinarith
  have mf (i : Fin p.bonds.length) : |isingField (negativeWeight p i) d|≤B := by
    have pos : (0:ℚ)≤(d:ℚ)^2-1 := by nlinarith
    rw [isingField,abs_of_nonneg (mul_nonneg (negW i).1 pos)]
    change _≤((A*(mediatorScaleBound A+1)^2:ℕ):ℚ); push_cast
    apply mul_le_mul (negW i).2 _ pos (Nat.cast_nonneg _); change (d:ℚ)^2-1≤(D+1:ℚ)^2; linarith
  let y := antiferroListing p d
  have cnt : y.fields.length≤2*A ∧ y.bonds.length≤3*A := by simp [y,antiferroListing]; omega
  refine ⟨cnt.1,cnt.2,?_⟩
  have yf (z) (hz' : z∈y.fields) : |z.1|≤B := by
    rcases List.mem_append.mp hz' with old|new
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp old; simpa using (hf v hv).trans simple
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new; exact mf i
  have yb (z) (hz' : z∈y.bonds) : |z.1|≤B := by
    rcases List.mem_append.mp hz' with old|new
    · rcases List.mem_append.mp old with orig|single
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp orig
        rw [abs_of_nonneg (le_max_right ..)]
        exact (max_le ((le_abs_self _).trans (hz _ hv)) (Nat.cast_nonneg _)).trans simple
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp single; exact mc i
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new; exact mc i
  have h := mass_le y B yf yb
  apply h.trans
  change _≤((5*A*B:ℕ):ℚ); exact_mod_cast Nat.mul_le_mul_right B (show y.fields.length+y.bonds.length≤5*A by omega)

theorem pin_weight_resource (m A Y : ℕ) (B g : ℚ) (ma : m≤2*A) (bp : 0≤B) (by' : B≤2*Y) (hg : 0<g) (inv : 1/g≤A) :
    commonPinWeight m B (g/16)≤1+128*(A+1)^2*(Y+1)^2+2*Y := by
  have hm : (m:ℚ)≤2*A := by exact_mod_cast ma
  have sq : B^2≤(2*(Y:ℚ))^2 := pow_le_pow_left₀ bp by' 2
  have mon : (m:ℚ)*B^2*(1/g)≤(2*A)*(2*(Y:ℚ))^2*A := by gcongr
  unfold commonPinWeight; apply Nat.ceil_le.mpr
  push_cast
  have eq : ((4/5:ℚ)^2*m*B^2/(g/16)+(6/5)*B)/(2*(5/4)) =
      (512/125)*(m*B^2*(1/g))+(12/25)*B := by field_simp; ring
  rw [eq]
  have le : (A:ℚ)^2*Y^2≤(A+1:ℚ)^2*(Y+1:ℚ)^2 := by gcongr <;> linarith
  nlinarith only [mon,by',le,sq_nonneg ((A:ℚ)*Y),Nat.cast_nonneg (α:=ℚ) Y]


private theorem pin_mass {n : ℕ} (y : PauliListing n) (W A : ℕ) (cntF : y.fields.length≤2*A) (cntB : y.bonds.length≤3*A)
    (mass : isingBudget y≤mediatorMassBound A) (ww : W≤transverseWeightBound A) :
    isingBudget (pinListing y W)≤finalTIMMassBound A := by
  let U := transverseWeightBound A+2*mediatorMassBound A
  let z := pinListing y W
  have count : z.fields.length+z.bonds.length≤9*A := by simp [z,pinListing]; omega
  have w : (W:ℚ)≤U := by exact_mod_cast (show W≤U by unfold U; omega)
  have my : (mediatorMassBound A:ℚ)≤U := by exact_mod_cast (show mediatorMassBound A≤U by unfold U; omega)
  have lim := pauli_coefficient_bound y
  have bound (v) (hv : v∈y.fields) : |v.1|≤mediatorMassBound A := (lim.2.1 _ hv).trans mass
  have zf (v) (hv : v∈z.fields) : |v.1|≤U := by
    rcases List.mem_append.mp hv with old|fresh
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp old; exact (bound _ hx).trans my
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp fresh; simpa using w
  have zb (v) (hv : v∈z.bonds) : |v.1|≤U := by
    rcases List.mem_append.mp hv with old|fresh
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp old; exact ((lim.2.2 _ hx).trans mass).trans my
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp fresh
      change |5/4*(y.fields.get i).1|≤U
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℚ)≤5/4)]
      have h := bound _ (y.fields.get_mem i); dsimp only [U]; push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) (transverseWeightBound A),Nat.cast_nonneg (α:=ℚ) (mediatorMassBound A)]
  apply (mass_le z U zf zb).trans
  exact_mod_cast Nat.mul_le_mul_right U count

theorem signed_description_resources {n : ℕ} (p : PauliListing n) (a b : ℚ) (A : ℕ) (size : n≤A) (ab : a<b)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (ginv : 1/(b-a)≤A)
    (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A) :
    let z := signedDescription p a b
    let w := boundedWeightWire z.listing z.lower z.upper
    w.1≤finalTIMQubitBound A ∧ w.2.1.length+w.2.2.1.length≤9*A ∧
      isingBudget z.listing≤finalTIMMassBound A := by
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  let y := antiferroListing p d
  let v := antiferroThresholds p a b d
  let B := 5/4*isingBudget y
  let W := commonPinWeight y.fields.length B ((v.2-v.1)/8)
  let z := signedDescription p a b
  have dp : 1≤d := Nat.le_max_left .. 
  have ds := mediator_scale_resource p (b-a) A (sub_pos.mpr ab) f m ginv hf hz
  obtain ⟨yf,yb,yy⟩ := mediator_listing_resources p d A dp ds f m hf hz
  change y.fields.length≤2*A at yf
  change y.bonds.length≤3*A at yb
  change isingBudget y≤mediatorMassBound A at yy
  have nonneg := (pauli_coefficient_bound y).1
  have gap : v.2-v.1=(b-a)/2 := by simp [v,antiferroThresholds]; ring
  have eps : (v.2-v.1)/8=(b-a)/16 := by rw [gap]; ring
  have wc : W≤transverseWeightBound A := by
    unfold W; rw [eps]; apply pin_weight_resource <;> first | exact yf | positivity | exact sub_pos.mpr ab | exact ginv | dsimp [B]; linarith
  have mass := pin_mass y W A yf yb yy wc
  change isingBudget z.listing≤finalTIMMassBound A at mass
  have outputGap : 3/8*(b-a)≤z.upper-z.lower := by
    change 3/8*(b-a)≤(transverseThresholds y.fields.length v.1 v.2 W).2-(transverseThresholds y.fields.length v.1 v.2 W).1
    unfold transverseThresholds; split_ifs <;> dsimp only <;> linarith
  have pos : 0<z.upper-z.lower := by linarith
  have rawInv : 1/(z.upper-z.lower)≤3*A := by
    rw [div_le_iff₀ pos]; have h := (div_le_iff₀ (sub_pos.mpr ab)).mp ginv
    nlinarith only [h,mul_le_mul_of_nonneg_left outputGap (Nat.cast_nonneg (α:=ℚ) A)]
  have pad : weightPadding z.listing z.lower z.upper≤1+finalTIMMassBound A+3*A := by
    unfold weightPadding; gcongr
    · exact Nat.ceil_le.mpr mass
    · apply Nat.ceil_le.mpr; exact_mod_cast rawInv
  have qs : z.size=n+p.bonds.length+y.fields.length := rfl
  change z.size+weightPadding z.listing z.lower z.upper≤finalTIMQubitBound A ∧ _ ∧ _
  refine ⟨by unfold finalTIMQubitBound; omega,?_,mass⟩
  change (boundedWeightWire z.listing z.lower z.upper).2.1.length+(boundedWeightWire z.listing z.lower z.upper).2.2.1.length≤9*A
  simp only [boundedWeightWire,PauliListing.wire,PauliListing.pad,List.length_map]
  change (pinListing y W).fields.length+(pinListing y W).bonds.length≤9*A
  simp [pinListing]; omega
theorem dense_TIM_listing_resources {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (A : ℕ)
    (hn : n+1≤A) (hJ : ∀ i j,|J i j|≤A) (ht : ∀ i,|t i|≤A) (hg : ∀ i,|g i|≤A) :
    let p := timListing (anchorJ J g) (anchorT t)
    p.fields.length≤A^2 ∧ p.bonds.length≤A^2 ∧ (∀ z∈p.fields,|z.1|≤A) ∧ ∀ z∈p.bonds,|z.1|≤A := by
  have af (i : Fin (n+1)) : |anchorT t i|≤A := by refine Fin.cases ?_ (fun i => ?_) i; simp [anchorT]; simpa [anchorT] using ht i
  have aj (i j : Fin (n+1)) : |anchorJ J g i j|≤A := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j; simp [anchorJ]; simpa [anchorJ] using hg j
    · refine Fin.cases ?_ (fun j => ?_) j; simp [anchorJ]; simpa [anchorJ] using hJ i j
  let js := anchorJ J g
  let ts := anchorT t
  let rows : Fin (n+1)→Fin (n+1)→List (ℚ × WitnessPair (Fin (n+1))) := fun i j => if h : i<j then [(js i j,⟨i,j,ne_of_lt h⟩)] else []
  have size (i j) : (rows i j).length≤1 := by simp only [rows]; split_ifs <;> simp
  have elem (i j z) (mem : z∈rows i j) : |z.1|≤A := by
    dsimp only [rows] at mem; split_ifs at mem
    · rw [List.mem_singleton] at mem; subst z; exact aj i j
    · exact False.elim (List.not_mem_nil mem)
  have flat {k : ℕ} {α : Type} (s : Fin k→List α) (m : ℕ) (h : ∀ i,(s i).length≤m) :
      (List.ofFn s).flatten.length≤k*m := by
    rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
    calc _≤∑ _ : Fin k,m := Finset.sum_le_sum (fun i _ => h i)
         _=k*m := by simp
  have fS : (gaugeFields ts).length≤n+1 := by simpa [gaugeFields] using (List.length_filter_le (fun z : ℚ×Fin (n+1) => decide (z.1≠0)) (List.ofFn (fun i => (|ts i|,i))))
  have mS : (timBonds js).length≤(n+1)*(n+1) := by
    apply flat
    intro i; simpa only [Nat.mul_one] using flat (rows i) 1 (size i)
  refine ⟨fS.trans (by nlinarith),mS.trans (by nlinarith [Nat.mul_self_le_mul_self hn]),?_,?_⟩
  · intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hz).1
    simpa using af i
  · intro z hz
    obtain ⟨l,hl,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨r,hr,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact elem i j z hz
end HYM072
