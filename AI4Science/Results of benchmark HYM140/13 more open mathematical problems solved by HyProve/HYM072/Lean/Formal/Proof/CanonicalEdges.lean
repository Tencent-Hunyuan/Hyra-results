import Formal.CanonicalEdges
import Formal.Proof.GraphFields
import Formal.Proof.ProgramMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding Polynomial
theorem graph_qubits_small : Small graphFormat Prod.fst := by
  refine ⟨X,fun z => ?_⟩; rw [eval_X]
  exact (graph_size_fields _ z (decode_written graph_codec z)).2.1

theorem edge_member_map : Maps (edgelabel.pair (sequence edgelabel)) bit (fun z => edgeIn z.1 z.2) := by
  let S := edgelabel.pair edgelabel
  have a := first edgelabel edgelabel
  have b := second edgelabel edgelabel
  have test := choose (eq_map (left_map a) (left_map b)) (eq_map (right_map a) (right_map b)) (constant S bit false)
  have row := choose test (constant S raw [true]) (constant S raw [])
  have iter := list_flat_writer edgelabel edgelabel _ (0,0) row
  have cmp := less (constant _ natural 0) (compose iter (word_length raw))
  convert cmp using 1
  funext z
  obtain ⟨e,es⟩ := z
  change EdgeLabel at e
  change List EdgeLabel at es
  change decide (e∈es)=decide (0<(es.flatMap (fun a => if (if decide (e.1=a.1) then decide (e.2=a.2) else false) then [true] else [])).length)
  apply decide_eq_decide.mpr
  rw [List.length_pos_iff_ne_nil,ne_eq,List.flatMap_eq_nil_iff]
  simp only [Function.comp_apply,decide_eq_true_eq,ite_eq_right_iff,ite_eq_left_iff]
  constructor
  · intro mem nils
    simpa using nils e mem
  · contrapose!
    intro no k mem
    have ne : e≠k := fun eq => no (eq ▸ mem)
    by_cases u : e.1=k.1 <;> by_cases v : e.2=k.2 <;> simp [u,v] <;> exact False.elim (ne (Prod.ext u v))

theorem graph_ranks_map : Maps graphFormat (sequence natural) graphRanks := by
  let S := graphFormat.pair natural
  have z := first graphFormat natural; have i := second graphFormat natural
  have n := compose z graph_qubits_map
  have a := div_map i n; have b := mod_map i n
  have eq := eq_map a b
  have ins := compose (pair (pair a b) (compose z graph_edges_map)) edge_member_map
  have ok := choose eq (constant S bit false) ins
  have row := choose ok (singleton_map i) (constant S (sequence natural) [])
  have run := PortableFormula.append_range row (mul_map graph_qubits_map graph_qubits_map) (small_mul graph_qubits_small graph_qubits_small)
  convert run using 1
  funext z
  unfold graphRanks
  generalize List.range _=xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases e : i/z.1=i%z.1 <;> by_cases m : (i/z.1,i%z.1)∈z.2.1 <;> simp [rankAccepted,edgeIn,e,m,Function.comp_def,ih]


private theorem enumMono {α : Type} [LinearOrder α] (s : Finset α) : StrictMono (fun i : Fin s.card => (s.orderIsoOfFin rfl i).val) :=
  (s.orderEmbOfFin rfl).strictMono

theorem graph_ranks_sorted (z : GraphWire) :
    (List.finRange (graphOn z.1 z.2.1).edges.card).map (rankAt z)=graphRanks z := by
  let G := graphOn z.1 z.2.1
  let ord := LinearOrder.lift' (finProdFinEquiv (m:=z.1) (n:=z.1)) finProdFinEquiv.injective
  have mono : StrictMono (rankAt z) := @enumMono _ ord G.edges
  have left : ((List.finRange G.edges.card).map (rankAt z)).Pairwise (·<·) := by
    rw [List.pairwise_map]
    exact (List.sortedLT_finRange _).pairwise.imp (fun h => mono h)
  have right : (graphRanks z).Pairwise (·<·) := List.pairwise_lt_range.filter _
  apply left.eq_of_mem_iff right
  intro k; simp only [List.mem_map,List.mem_finRange,true_and,graphRanks,List.mem_filter,List.mem_range,rankAccepted,decide_eq_true_eq]
  constructor
  · rintro ⟨i,rfl⟩
    let p := edgeListing G i
    have hk := (finProdFinEquiv p.val).isLt
    have inv := finProdFinEquiv.symm_apply_apply p.val
    have a : rankAt z i/z.1=p.val.1.val := congrArg (fun t : Fin z.1×Fin z.1 => t.1.val) inv
    have b : rankAt z i%z.1=p.val.2.val := congrArg (fun t : Fin z.1×Fin z.1 => t.2.val) inv
    have mem := (Finset.mem_filter.mp p.property).2
    exact ⟨hk,by rw [a,b]; exact ⟨fun h => mem.1 (Fin.ext h),mem.2⟩⟩
  · rintro ⟨hk,ne,mem⟩
    let p := finProdFinEquiv.symm (⟨k,hk⟩ : Fin (z.1*z.1))
    have legal : p∈G.edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => ne (congrArg Fin.val e),mem⟩
    let e : G.edges := ⟨p,legal⟩
    refine ⟨(edgeListing G).symm e,?_⟩
    change (finProdFinEquiv ((edgeListing G) ((edgeListing G).symm e)).val).val=k
    rw [Equiv.apply_symm_apply]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)
end HYM072.PolynomialMaps
