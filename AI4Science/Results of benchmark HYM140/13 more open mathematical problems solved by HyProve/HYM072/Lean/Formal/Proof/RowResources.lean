import Formal.RowResources
import Formal.Proof.RawGraphSize
import Formal.Proof.AssemblyTotals
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem whole_row_budget (Q : Polynomial ℕ) (x : goodWire Q) :
    let z := x.val; let K := countK z; let k := outerExp z; let B := (rowBudget Q).eval (N z)
    N z≤B ∧ K≤B ∧ initialBoundary z K k≤B ∧ edgeCaps (wireRowList z K k) B := by
  let z := x.val; let K := countK z; let k := outerExp z; let S := N z
  let a := z.2.2.2.1; let b := z.2.2.2.2
  let as := linearLabels z.1 z.2.1; let es := pairLabels z.1 z.2.2.1
  let y := simulateWire S z
  let B := (rowBudget Q).eval S
  have dec := decode_written occurrence_codec z
  obtain ⟨s,n,len⟩ := occurrence_wire_counts _ _ dec
  change 1≤S at s; change z.1≤S at n; change z.2.1.length+z.2.2.1.length≤S at len
  have m : as.length≤S := (List.length_filterMap_le ..).trans (by omega)
  have M : es.length≤S := (List.length_filterMap_le ..).trans (by omega)
  have ⟨lo,hi⟩ := occurrence_threshold_lengths _ _ dec
  have ⟨vc,ec,_,_⟩ := occurrence_output_resources S Q a b as.get (fun j => (es.get j).1) (fun j => (es.get j).2)
    s n m M x.property.2.1 x.property.2.2 lo hi
  change y.1≤_ at vc; change y.2.1.length≤_ at ec
  obtain ⟨vertex,rows⟩ := wire_listing_correct z x.property.1
  change initialBoundary z K k+S=y.1 at vertex
  change (wireRowList z K k).Perm y.2.1 at rows
  have bounds := occurrence_size_arguments S Q (sourceGap z) x.property.2.1 x.property.2.2
    (by omega : z.2.1.length≤S) (by omega : z.2.2.1.length≤S)
  have kB : K≤(chainCountPoly Q).eval S := bounds.1
  let R := max 1 (1/sourceGap z)
  have r1 : 1≤R := le_max_left ..
  have pos : 0<R := zero_lt_one.trans_le r1
  have gap : 1/R≤sourceGap z := (div_le_iff₀ pos).mpr (by
    have h := (div_le_iff₀ x.property.2.1).mp (le_max_right 1 (1/sourceGap z)); linarith)
  have good : legalGraph y := (occurrence_to_graph S a.value b.value as.get (fun j => (es.get j).1) (fun j => (es.get j).2)
    (fun _ => R) monotone_const (fun _ => r1) s m M gap).1
  have lenEq := rows.length_eq
  change S≤B ∧ K≤B ∧ initialBoundary z K k≤B ∧ edgeCaps (wireRowList z K k) B
  have sB : S+(chainCountPoly Q).eval S+(assembledVertexPoly Q).eval S+(assembledEdgePoly Q).eval S=B := by simp only [B,rowBudget,eval_add,eval_X]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro e he; have ⟨l,r,_⟩ := good.2.1 e (rows.mem_iff.mp he); omega

theorem section_job_lists (z : OccWire) (K : ℕ) :
    let ps := jobPrefix true z.1 K z.2.2.1
    let ss := jobPrefix false z.1 K (oneLabels z.2.1)
    ps++ss=wireJobs z K ∧ seedPrefix z.1 z.2.2.1=wireSeeds z := by
  have single (xs : List EdgeLabel) (j : ℕ) : (xs.zipIdx j).flatMap (fun q => groupJobs false z.1 K q.2 q.1)=xs.map (fun e => (Kind.single,e.1)) := by
    induction xs generalizing j with
    | nil => rfl
    | cons e xs ih => simp only [List.zipIdx_cons,List.flatMap_cons,List.map_cons,ih]; rfl
  refine ⟨?_,rfl⟩; simp only [jobPrefix,single,oneLabels,List.map_map,Function.comp_def,wireJobs]; rfl

end HYM072.AssemblyInput
