import Formal.TileCache
import Formal.Proof.AssemblyTiles
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows Polynomial

private theorem prepared_other (t : Kind) (b : Bank) (i : Public) (h : ∀ p,i≠parameterKey p) :
    prepared t b i=b i := unassigned_bank _ _ _ _ _ _ (fun p _ => h p)

theorem tile_unchanged (t : Kind) (K k : ℕ) (b : Bank) (i : Public)
    (param : ∀ p,i≠parameterKey p) (cal : i≠.x ∧ i≠.z ∧ i≠.plus ∧ i≠.minus)
    (records : ∀ q,i≠tileKey t q) : tileReady t K k b i=b i := by
  unfold tileReady cacheTile
  rw [unassigned_bank _ _ _ _ _ _ (fun q _ => records q)]
  simp only [PortCalibration.settingsBase,PortCalibration.savedX,Function.update_of_ne cal.1,
    Function.update_of_ne cal.2.1,Function.update_of_ne cal.2.2.1,Function.update_of_ne cal.2.2.2,prepared_other t b i param]

theorem cached_tile_values (t : Kind) (K k : ℕ) (b : Bank) (hk : 20≤K) (den : value (b .den)=2^(k+9))
    (precision : value (b (workKey .precision))=2^k) : tileValues (tileView (tileReady t K k b) t) t K k := by
  let s := tileSetting K k t
  let ready := PortCalibration.settingsBase (prepared t b) s
  let v := fun i => value (ready (shapeKey i))
  have ed : s.den=2^(k+9) := (PortCalibration.calibration_fields _ _ _ _ (tile_calibration K k hk t)).2.2.1
  have cd : v .den=s.den := by
    change value (prepared t b (.den:Public))=_
    rw [prepared_other t b .den (by intro p; cases p <;> decide),den,ed]
  have read : physicalShape.matches v s (2^k) := by
    refine ⟨cd,canonical_nat_value _,canonical_nat_value _,canonical_nat_value _,canonical_nat_value _,?_⟩
    change value (prepared t b (workKey .precision))=_
    rw [prepared_other t b _ (by intro p; cases p <;> decide),precision]
  have elem (i : TileField) : tileView (tileReady t K k b) t i=(tileComponent i).eval v := by
    have eq := assigned_bank shapeKey (tileKey t) (by intro x y e; injection e with e; injection e with e)
      tileComponent ready tileList i (by cases i <;> decide)
    exact (congrArg value eq).trans (canonical_nat_value _)
  obtain ⟨dp,off,fresh,rows⟩ := port_metadata_values physicalShape v s (2^k) (by positivity) read
  have eqe : 2^(k+7)=128*2^k := by rw [pow_add,Nat.mul_comm]; rfl
  refine ⟨⟨ed.symm,?_,?_,?_,?_,rfl⟩,?_,?_,?_,?_⟩
  · exact (elem .x).trans read.2.1
  · exact (elem .z).trans read.2.2.1
  · exact (elem .plus).trans read.2.2.2.1
  · exact (elem .minus).trans read.2.2.2.2.1
  · rw [elem]; simpa only [tileComponent,tilePort,assemblePort,eqe,Nat.cast_pow,Nat.cast_ofNat,s] using fresh
  · exact (elem .edges).trans rows
  · rw [elem]; exact dp
  · rw [elem,elem,elem]; simpa only [tileComponent,tilePort,assemblePort,eqe,Nat.cast_pow,Nat.cast_ofNat,s,RatioExpr.eval] using off

theorem tile_preserves_input (t : Kind) (K k : ℕ) (b : Bank) (i : Public) (h : permanent i) :
    tileReady t K k b i=b i := by
  cases i <;> try contradiction
  case data a => cases a <;> try contradiction
                 all_goals exact tile_unchanged _ _ _ _ _ (by intro p; cases p <;> intro e <;> cases e) (by refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> cases e) (by intro q eq; cases eq)
  exact tile_unchanged _ _ _ _ _ (by intro p; cases p <;> decide) (by decide) (by intro q eq; cases eq)

theorem tiled_input (ts : List Kind) (K k : ℕ) (b : Bank) (i : Public) (h : permanent i) : tiled ts K k b i=b i := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact (tile_preserves_input t _ _ _ _ h).trans ih

theorem tiled_values (ts : List Kind) (K k : ℕ) (b : Bank) (hK : 20≤K) (den : value (b .den)=2^(k+9))
    (precision : value (b (workKey .precision))=2^k) (t : Kind) (mem : t∈ts) :
    tileValues (tileView (tiled ts K k b) t) t K k := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    let mid := tiled ts K k b
    by_cases eq : t=a
    · subst a; exact cached_tile_values t K k mid hK ((congrArg value (tiled_input ts K k b .den trivial)).trans den)
        ((congrArg value (tiled_input ts K k b (workKey .precision) trivial)).trans precision)
    · have same : tileView (tileReady a K k mid) t=tileView mid t := by
        funext i; apply congrArg value
        exact tile_unchanged _ _ _ _ _ (by intro p; cases p <;> intro e <;> cases e)
          (by refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> cases e) (by intro j e; injection e with e; injection e with he; exact eq he)
      change tileValues (tileView (tileReady a K k mid) t) t K k
      rw [same]; exact ih ((List.mem_cons.mp mem).resolve_left eq)

theorem tiled_program (ts : List Kind) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (K k B : ℕ),
    20≤K → value (b (workKey .k))=K → value (b .den)=2^(k+9) → 2^(k+9)≤B → (∀ i,(start b i).length≤B) →
    Runs a (start b) (start (tiled ts K k b)) (P.eval B) := by
  induction ts with
  | nil =>
    obtain ⟨a,P,run⟩ := straight_program ([] : List (Instruction R))
    exact ⟨a,P,fun b K k B _ _ _ _ w => run _ _ _ w rfl⟩
  | cons t ts ih =>
    obtain ⟨a,F,first⟩ := ih
    obtain ⟨c,G,next⟩ := calibrated_tile_program t
    let U := Polynomial.X+F
    refine ⟨a.seq c,F+G.comp U,?_⟩; intro b K k B legal scale den cap sz
    have f := first b K k B legal scale den cap sz
    have wf (i : R) : (start (tiled ts K k b) i).length≤U.eval B := by simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after f sz i
    have g := next _ K k _ legal ((congrArg value (tiled_input ts K k b (workKey .k) trivial)).trans scale)
      ((congrArg value (tiled_input ts K k b .den trivial)).trans den) (cap.trans (by simp [U,eval_add])) wf
    simpa only [eval_add,eval_comp,tiled,List.foldr_cons] using run_sequence _ _ _ _ _ _ _ f g

theorem occurrence_tile_program (Q : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ u : admissible Q,
    let z := u.val
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (assembledBank z)) (P.eval (N z)) ∧
    ∀ t,tileValues (tileView (assembledBank z) t) t (countK z) (outerExp z) := by
  obtain ⟨a,F,scale⟩ := occurrence_scale_program Q
  obtain ⟨c,G,tiles⟩ := tiled_program allTiles
  let U := Polynomial.X+F+512*gridArgumentPoly Q
  refine ⟨a.seq c,F+G.comp U,?_⟩; intro u; let z := u.val
  have f := scale u
  have hN : 1≤N z := (occurrence_wire_counts _ z (decode_written occurrence_codec _)).1
  have K : 20≤countK z := (precision_for_occurrences _ _ hN u.property.1).1
  have hk : value (scaled z (workKey .k))=countK z := canonical_nat_value _
  have den : value (scaled z .den)=2^(outerExp z+9) := canonical_nat_value _
  have hp : value (scaled z (workKey .precision))=2^(outerExp z) := binary_power_value _
  have sz (i : R) : (Function.update (fun _ => []) src (occField.write z) i).length≤N z := by
    by_cases eq : i=src <;> simp [Function.update,eq,N]
  have w (i : R) : (start (scaled z) i).length≤U.eval (N z) := by
    have le := WeightedRecords.stack_width_after f sz i
    change (start (scaled z) i).length≤N z+F.eval (N z) at le
    exact le.trans (by simp [U,eval_add])
  have cap : 2^(outerExp z+9)≤U.eval (N z) := by
    rw [pow_add,mul_comm]; change 512*2^outerExp z≤_
    simp only [U,eval_add,eval_mul,eval_ofNat]
    exact (Nat.mul_le_mul_left 512 (precision_exponent_bounds Q u).2).trans (Nat.le_add_left _ _)
  have g := tiles _ _ _ _ K hk den cap w
  refine ⟨?_,fun t => tiled_values allTiles _ _ _ K den hp t (by cases t <;> decide)⟩
  simpa only [assembledBank,eval_add,eval_comp,z] using run_sequence _ _ _ _ _ _ _ f g

end HYM072.AssemblyInput
