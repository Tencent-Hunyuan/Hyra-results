import Formal.GraphRowMachine
import Formal.Proof.RowResources
import Formal.Proof.SectionMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

private theorem ready_work (z : OccWire) (w : Work) (h : w≠.k ∧ w≠.precision ∧ w≠.power) : assembledBank z (workKey w)=[] := by
  unfold assembledBank; rw [tiled_input _ _ _ _ (workKey w) trivial]
  cases w <;> first | rfl | simp at h

private theorem clear_cursor (b : Bank) :
    straightEval [.assign src (.constant [])] (start b)=some (start (cursor b [])) := by
  simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext i; cases i with
  | slot f => by_cases hit : f=key .text <;> simp [src,atKey,cursor,start,state,Function.update,hit]
  | _ => rfl

theorem graph_row_program (Q : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ u : goodWire Q,
    let z := u.val
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (finalRows z)) (P.eval (N z)) ∧
    availableTiles (countK z) (outerExp z) (finalRows z) := by
  obtain ⟨reader,F,setup⟩ := occurrence_tile_program Q
  obtain ⟨save,G,begin⟩ := bank_natural_writer boundaryWord (workKey .offset)
  obtain ⟨pairs,H,put⟩ := section_machine true
  obtain ⟨singles,J,get⟩ := section_machine false
  obtain ⟨last,L,clear⟩ := straight_program ([.assign src (.constant [])] : List (Instruction R))
  let U := Polynomial.X+F
  let V := U+G.comp U+rowBudget Q
  let W := V+H.comp V
  let Z := W+J.comp W
  refine ⟨(((reader.seq save).seq pairs).seq singles).seq last,F+G.comp U+H.comp V+J.comp W+L.comp Z,?_⟩
  intro u; let z := u.val; let S := N z; let K := countK z; let k := outerExp z
  let b := assembledBank z; let c := codeBank z; let d := afterPairRows z; let r := afterAllRows z
  let ps := jobPrefix true z.1 K z.2.2.1; let ss := jobPrefix false z.1 K (oneLabels z.2.1)
  have srcW (i : R) : (Function.update (fun _ => []) src (occField.write z) i).length≤S := by
    by_cases h : i=src <;> simp [Function.update,h,S,N]
  obtain ⟨f,tiles⟩ := setup (validGap u)
  change Runs reader (Function.update (fun _ => []) src (occField.write z)) (start b) (F.eval S) at f
  have wf (i : R) : (start b i).length≤U.eval S := by simpa only [b,U,eval_add,eval_X] using WeightedRecords.stack_width_after f srcW i
  obtain ⟨basic,sk,de,bp⟩ := assembly_base_fields z
  have av : availableTiles K k b := ⟨tiles,de,bp⟩
  have g := begin b _ wf
  have size := (bank_graph_sizes z b basic sk tiles).1
  rw [size] at g
  have wg (i : R) : (start c i).length≤V.eval S := by
    have h := WeightedRecords.stack_width_after g wf i; change (start c i).length≤U.eval S+G.eval (U.eval S) at h
    simp only [V,eval_add,eval_comp]; omega
  obtain ⟨sB,kB,top,es⟩ := whole_row_budget Q u
  let B := (rowBudget Q).eval S
  change S≤B at sB; change K≤B at kB; change initialBoundary z K k≤B at top
  have BV : B≤V.eval S := by simp [V,B,eval_add]
  have VW : V.eval S≤W.eval S := by simp [W,eval_add]
  have BW := BV.trans VW
  have dec := decode_written occurrence_codec z
  obtain ⟨_,n,ct⟩ := occurrence_wire_counts _ _ dec
  change z.1≤S at n; change z.2.1.length+z.2.2.1.length≤S at ct
  have smaller := sB.trans BV
  have smaller' := sB.trans BW
  have legs := u.property.1
  have labels : ∀ e∈z.2.2.1,e.1≤V.eval S ∧ e.2≤V.eval S := by
    intro e he; obtain ⟨a,bb,_⟩ := legs.2.1 e he; exact ⟨a.le.trans (n.trans smaller),bb.le.trans (n.trans smaller)⟩
  have can : canonicalCursor c := by change wordNat _=wordNat (value (wordNat _)); rw [canonical_nat_value]
  have init : nextFree c=initialBoundary z K k := canonical_nat_value _
  have jobs : ps++ss=wireJobs z K := (section_job_lists z K).1
  have portCaps : edgeCaps (forwardRows K k (nextFree c) ps++forwardRows K k (nextFree c-freshSum K k ps) ss) B := by
    rw [←forward_row_append,jobs,init]
    have all := es.1; change (wireSeeds z++forwardRows K k (initialBoundary z K k) (wireJobs z K)).length≤B at all
    rw [List.length_append] at all
    exact ⟨by omega,fun e he => es.2 e (List.mem_append_right _ he)⟩
  have pcl := portCaps.1; rw [List.length_append] at pcl
  have pc : edgeCaps (forwardRows K k (nextFree c) ps) (V.eval S) :=
    ⟨by omega,fun e he => ⟨(portCaps.2 e (List.mem_append_left _ he)).1.trans BV,(portCaps.2 e (List.mem_append_left _ he)).2.trans BV⟩⟩
  have ce (w : Work) (ok : w≠.offset) (wq : w≠.k ∧ w≠.precision ∧ w≠.power) : c (workKey w)=[] := by
    change Function.update b (workKey .offset) _ (workKey w)=[]
    rw [Function.update_of_ne (by intro eq; injection eq with eq; injection eq with eq; exact ok eq)]
    exact ready_work z w wq
  have cb (i : Basic) : c (key i)=collected z (key i) := basic i
  have pairsrc : c (inputSection true)=z.2.2.1.flatMap (entryBytes true)++thresholds z := cb .rightSource
  have h := put K k z.1 (V.eval S) c z.2.2.1 (thresholds z) pairsrc
    ((congrArg value (cb .pairs)).trans (canonical_nat_value _)) ((congrArg value (cb .nodes)).trans (canonical_nat_value _))
    ((by omega : z.2.2.1.length≤S).trans smaller) (n.trans smaller) (kB.trans BV) wg av sk can (init ▸ top.trans BV) labels pc
    (ce .u (by decide) (by decide)) (ce .v (by decide) (by decide))
  have wh (i : R) : (start d i).length≤W.eval S := by
    change (start (cursor (recordBase true z.1 K k c z.2.2.1) (thresholds z)) i).length≤_
    simpa only [W,eval_add,eval_comp] using WeightedRecords.stack_width_after h wg i
  have coord : nextFree d=nextFree c-freshSum K k ps := advance_cursor _ _ _ _
  have sCaps : edgeCaps (forwardRows K k (nextFree d) ss) (W.eval S) := by
    rw [coord]
    exact ⟨by omega,fun e he => ⟨(portCaps.2 e (List.mem_append_right _ he)).1.trans BW,(portCaps.2 e (List.mem_append_right _ he)).2.trans BW⟩⟩
  let xs := oneLabels z.2.1
  have ln : xs.length=z.2.1.length := by simp [xs,oneLabels]
  have bytes : d (inputSection false)=xs.flatMap (entryBytes false)++rightList z := by
    have raw : d (inputSection false)=leftPayload z := cb .leftSource
    rw [raw]; simp [xs,leftPayload,oneLabels,List.flatMap_map,entryBytes,intField]
  have labels' (q) (hq : q∈xs) : q.1≤W.eval S ∧ q.2≤W.eval S := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact ⟨(legs.1 a ha).le.trans (n.trans smaller'),Nat.zero_le _⟩
  have j := get K k z.1 (W.eval S) d xs (rightList z) bytes
    ((congrArg value (cb .singles)).trans ((canonical_nat_value _).trans ln.symm))
    ((congrArg value (cb .nodes)).trans (canonical_nat_value _))
    ((by omega : xs.length≤S).trans smaller') (n.trans smaller') (kB.trans BW) wh av sk (advance_is_canonical _ _ c ps) (by rw [coord,init]; omega) labels' sCaps
    (ce .u (by decide) (by decide)) (ce .v (by decide) (by decide))
  have wj (i : R) : (start r i).length≤Z.eval S := by
    change (start (cursor (recordBase false z.1 K k d xs) (rightList z)) i).length≤_
    simpa only [Z,eval_add,eval_comp] using WeightedRecords.stack_width_after j wh i
  have l := clear _ (start (finalRows z)) _ wj (clear_cursor r)
  refine ⟨?_,av⟩
  simpa only [S,z,eval_add,eval_comp] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ f g) h) j) l
end HYM072.AssemblyInput
