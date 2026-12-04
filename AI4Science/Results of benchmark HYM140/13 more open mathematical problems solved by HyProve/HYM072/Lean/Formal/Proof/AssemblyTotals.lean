import Formal.AssemblyTotals
import Formal.Proof.WireListing
import Formal.Proof.RecordListWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem wire_job_total {A : Type} [AddCommMonoid A] (z : OccWire) (K : ℕ) (f : Kind → A) :
    ((wireJobs z K).map (fun q => f q.1)).sum=totalByKind z.2.1.length z.2.2.1.length K f := by
  have tail (xs : List ℕ) : (xs.map (fun _ => f .single)).sum=xs.length • f .single := by simp
  have pair (js : List (EdgeLabel × ℕ)) :
      ((js.flatMap (fun q => pairJobs z.1 K q.2 q.1)).map (fun q => f q.1)).sum=js.length • ((2*K) • f .clamp+f .left+f .right) := by
    induction js with
    | nil => simp
    | cons q js ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,succ_nsmul,ih]
      simp [pairJobs,two_mul,add_nsmul]; abel
  simp only [wireJobs,List.map_append,List.sum_append,pair,List.length_zipIdx,List.map_map,Function.comp_def,tail,totalByKind]
  ac_rfl

theorem forward_count (K k top : ℕ) (js : List Job) :
    (forwardRows K k top js).length=(js.map (fun q => (tileRows K k q.1).length)).sum := by
  induction js generalizing top with
  | nil => rfl
  | cons q js ih => simp only [forwardRows,List.length_append,placedAt,List.length_map,List.map_cons,List.sum_cons,ih]

theorem assembly_base_fields (z : OccWire) :
    (∀ i : Basic,assembledBank z (key i)=collected z (key i)) ∧ value (assembledBank z (workKey .k))=countK z ∧
    value (assembledBank z .den)=2^(outerExp z+9) ∧ value (assembledBank z (workKey .precision))=2^outerExp z := by
  have eq (i : Public) (h : permanent i) : assembledBank z i=scaled z i := tiled_input _ _ _ _ _ h
  refine ⟨fun i => (eq (key i) trivial).trans rfl,?_,?_,?_⟩
  · rw [eq (workKey .k) trivial]; exact canonical_nat_value _
  · rw [eq .den trivial]; exact canonical_nat_value _
  · rw [eq (workKey .precision) trivial]; exact binary_power_value _

theorem bank_graph_sizes (z : OccWire) (b : Bank) (basics : ∀ i : Basic,b (key i)=collected z (key i))
    (scale : value (b (workKey .k))=countK z) (tiles : ∀ t,tileValues (tileView b t) t (countK z) (outerExp z)) :
    boundaryWord.eval (vbank b)=initialBoundary z (countK z) (outerExp z) ∧ edgesWord.eval (vbank b)=(wireRowList z (countK z) (outerExp z)).length := by
  let K := countK z; let k := outerExp z
  have read (i : Basic) : vbank b (atKey i)=value (collected z (key i)) := congrArg value (basics i)
  have m : vbank b (atKey .singles)=z.2.1.length := (read _).trans (canonical_nat_value _)
  have M : vbank b (atKey .pairs)=z.2.2.1.length := (read _).trans (canonical_nat_value _)
  have n : vbank b (atKey .nodes)=z.1 := (read _).trans (canonical_nat_value _)
  have total (f : Kind → WordExpr R) : (totalWord f).eval (vbank b)=totalByKind z.2.1.length z.2.2.1.length K (fun t => (f t).eval (vbank b)) := by
    simp only [totalWord,WordExpr.eval,Operation.apply,numeral_eval,totalByKind,nsmul_eq_mul,m,M]; rw [show vbank b (work .k)=K from scale]; rfl
  have fresh (t : Kind) : (cacheWord t .fresh).eval (vbank b)=(tilePort K k t).fresh := (tiles t).2.1
  have edges (t : Kind) : (cacheWord t .edges).eval (vbank b)=(tileRows K k t).length := (tiles t).2.2.1
  have seed : (wireSeeds z).length=3*z.2.2.1.length := by simp [wireSeeds,seedJob,List.length_flatMap,Nat.mul_comm]
  constructor
  · simp only [boundaryWord,WordExpr.eval,Operation.apply,numeral_eval,n,M,total,fresh,initialBoundary,freshSum]; exact congrArg (fun v => z.1+2*z.2.2.1.length+v) (wire_job_total z K (fun t => (tilePort K k t).fresh)).symm
  · simp only [edgesWord,WordExpr.eval,Operation.apply,numeral_eval,M,total,edges,wireRowList,List.length_append,seed,forward_count]; exact congrArg (fun v => 3*z.2.2.1.length+v) (wire_job_total z K (fun t => (tileRows K k t).length)).symm

end HYM072.AssemblyInput
