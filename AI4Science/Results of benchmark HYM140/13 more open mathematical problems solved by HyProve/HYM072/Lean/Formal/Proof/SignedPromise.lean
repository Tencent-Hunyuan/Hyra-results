import Formal.SignedPromise
import Formal.Proof.SignedSpecification
import Formal.Proof.TIMResources
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding WeightSummary WeightedRecords PinRows Polynomial

private theorem transferred {I J : Type} (ys : List (ℚ×I)) (xs : List (Fraction×J)) (tag : I→J) (f : ℚ→Prop)
    (eq : ys.map (fun v => (v.1,tag v.2))=valuesOf xs) (cert : ∀ x∈xs,f x.1.value) :
    ∀ v∈ys,f v.1 := by
  intro v hv
  have w := List.mem_map_of_mem (f:=fun u : ℚ×I => (u.1,tag u.2)) hv
  rw [eq] at w
  obtain ⟨x,h,eq⟩ := List.mem_map.mp w
  exact (congrArg Prod.fst eq) ▸ cert x h

private theorem promised_fields {n : ℕ} (z : WeightedWire) (p : PauliListing n) (U : ℕ) (size : z.1=n)
    (ff : valuesOf z.2.1=physicalFields p) (bb : valuesOf z.2.2.1=physicalBonds p)
    (pos : p.nonnegative) (mass : isingBudget p≤U) :
    (∀ e∈z.2.1,e.2<z.1 ∧ 0≤e.1.value ∧ e.1.value≤U) ∧
    (∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2 ∧ 0≤e.1.value ∧ e.1.value≤U) := by
  obtain ⟨_,f,b⟩ := pauli_coefficient_bound p
  constructor
  · intro e he
    have m := List.mem_map_of_mem (f:=fun x : Fraction×ℕ => (x.1.value,x.2)) he
    change _∈valuesOf z.2.1 at m; rw [ff] at m
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
    obtain ⟨w,i⟩ := Prod.mk.inj eq
    rw [←w,←i,size]; exact ⟨v.2.isLt,pos.1 _ hv,(le_abs_self _).trans ((f _ hv).trans mass)⟩
  · intro e he
    have m := List.mem_map_of_mem (f:=fun x : Fraction×EdgeLabel => (x.1.value,x.2)) he
    change _∈valuesOf z.2.2.1 at m; rw [bb] at m
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
    obtain ⟨w,i⟩ := Prod.mk.inj eq
    rw [←w,←i,size]
    exact ⟨v.2.first.isLt,v.2.second.isLt,fun h => v.2.distinct (Fin.ext h),pos.2 _ hv,(le_abs_self _).trans ((b _ hv).trans mass)⟩

theorem signed_transfer (P : Polynomial ℕ) (z : WeightedWire) (pr : SignedPromise P (inputSize z) z) :
    let w := signedOutput z
    inputSize z≤ inputSize w ∧ WeightedPromise (evalReal (mediatorBound P)) (evalReal (mediatorBound P)) (inputSize w) w ∧
    |transverseEnergy w-(transverseEnergy z-(shiftedAt z:ℝ))|≤((WeightSummary.gap z:ℝ)/4) ∧
    (transverseEnergy z≤z.2.2.2.1.value → transverseEnergy w≤w.2.2.2.1.value) ∧
    ((z.2.2.2.2.value:ℝ)≤transverseEnergy z → (w.2.2.2.2.value:ℝ)≤transverseEnergy w) ∧
    WeightSummary.gap w=WeightSummary.gap z/2 := by
  let N := inputSize z; let L := P.eval N; let A := N+L+1
  let w := signedOutput z; let p := sourceListing z; let d := scaleAt z
  let y := antiferroListing p d; let pad := y.pad N
  let U := (mediatorBound P).eval (inputSize w)
  obtain ⟨gp,inv,fs,bs⟩ := pr
  obtain ⟨ff,bb⟩ := source_labels z (fun e he => (fs e he).1) (fun e he => ⟨(bs e he).1,(bs e he).2.1,(bs e he).2.2.1⟩)
  obtain ⟨ml,scale,shift⟩ := signed_parameters z p ff bb
  obtain ⟨size,fout,bout⟩ := signed_records z p ff bb
  have certF := transferred p.fields z.2.1 Fin.val (fun q => 0≤q ∧ |q|≤(L:ℚ)) ff (fun e h => (fs e h).2)
  have certB := transferred p.bonds z.2.2.1 (fun e => (e.first.val,e.second.val)) (fun q => |q|≤(L:ℚ)) bb (fun e h => (bs e h).2.2.2)
  have len : N≤ inputSize w := by
    have n := (weighted_raw_counts _ w (decode_written weighted_codec _)).1
    change z.1+z.2.2.1.length+N≤ inputSize w at n; omega
  have ul : 1+2*A+mediatorMassBound A≤U := by
    have m := nat_poly_mono (mediatorBound P) len
    simpa [U,A,L,N,mediatorBound,mediatorMassBound,mediatorCoefficientBound,mediatorScaleBound] using m
  have al : L≤A := by dsimp [A]; omega
  have lr : (L:ℚ)≤A := by exact_mod_cast al
  have nl : p.fields.length=z.2.1.length := by simpa [physicalFields,valuesOf] using congrArg List.length ff
  have cnt := (weighted_raw_counts _ z (decode_written weighted_codec _)).2
  change z.2.1.length+z.2.2.1.length≤N at cnt
  have ns : N≤A := by dsimp [A]; omega
  have fl : p.fields.length≤A := by omega
  have bl : p.bonds.length≤A := by omega
  have hf := fun e he => (certF e he).2.trans lr
  have hb := fun e he => (certB e he).trans lr
  have bound := mediator_scale_resource p (WeightSummary.gap z) A gp fl bl (inv.trans lr) hf hb
  have ds : d≤mediatorScaleBound A := by simpa only [d,scale] using bound
  have res := (mediator_listing_resources p d A (Nat.le_max_left ..) ds fl bl hf hb).2.2
  have hmass : isingBudget pad=isingBudget y := by simp [pad,isingBudget,PauliListing.pad,List.map_map,Function.comp_def]
  have ypos := antiferromagnetic_nonnegative p d (Nat.le_max_left ..)
  have pos : pad.nonnegative := by
    simpa only [pad,y,PauliListing.nonnegative,PauliListing.pad,List.forall_mem_map] using ypos
  have mass : isingBudget pad≤U := hmass ▸ res.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨fw,bw⟩ := promised_fields w pad U size fout bout pos mass
  have e : transverseEnergy w=matrixGround (y.matrixWith negativeX) :=
    (represented_transverse w pad size fout bout).trans (negativeX_padding_ground y N)
  have result := antiferromagnetic_listing_transfer p _ _ (sub_pos.mp gp) (fun e he => (certF e he).1)
  dsimp only at result
  change d=signedScale p.bonds.length (isingBudget p) (z.2.2.2.2.value-z.2.2.2.1.value) at scale
  rw [←scale] at result
  have l := (signed_limits_encoded z false).2
  have h := (signed_limits_encoded z true).2
  change w.2.2.2.1.value=_ at l; change w.2.2.2.2.value=_ at h
  simp only [Bool.false_eq_true,ite_false,ite_true] at l h
  let th := antiferroThresholds p z.2.2.2.1.value z.2.2.2.2.value d
  have lo : th.1=w.2.2.2.1.value := by rw [l,shift]; rfl
  have hi : th.2=w.2.2.2.2.value := by rw [h,shift]; rfl
  have gap : WeightSummary.gap w=WeightSummary.gap z/2 := by
    change w.2.2.2.2.value-w.2.2.2.1.value=_; rw [←lo,←hi]; exact result.2.2.2.2
  have up : 0<(U:ℚ) := by exact_mod_cast (show 0<U by omega)
  have gi : 1/(U:ℚ)≤WeightSummary.gap w := by
    rw [gap,div_le_iff₀ up]
    have u : 2*(L:ℚ)≤U := by exact_mod_cast (show 2*L≤U by omega)
    have h := (div_le_iff₀ gp).mp inv
    nlinarith [mul_le_mul_of_nonneg_right u gp.le]
  dsimp only
  refine ⟨len,⟨show 0<(U:ℝ) by exact_mod_cast up,show 1/(U:ℝ)≤(WeightSummary.gap w:ℝ) by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr gi,?_,?_⟩,?_,?_,?_,gap⟩
  · intro q i mem; obtain ⟨r,v,b⟩ := fw (q,i) mem; exact ⟨r,v,show (q.value:ℝ)≤(U:ℝ) by exact_mod_cast b⟩
  · intro q i j mem; obtain ⟨a,b,c,v,h⟩ := bw (q,i,j) mem; exact ⟨a,b,c,v,show (q.value:ℝ)≤(U:ℝ) by exact_mod_cast h⟩
  · rw [show transverseEnergy (signedOutput z)=_ from e,shift]; exact result.2.1
  · rw [show transverseEnergy (signedOutput z)=_ from e,←lo]; exact result.2.2.1
  · rw [show transverseEnergy (signedOutput z)=_ from e,←hi]; exact result.2.2.2.1

end HYM072.SignedTotals
