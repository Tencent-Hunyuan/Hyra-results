import Formal.ListAccess
import Formal.Proof.SequenceMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open FramedMachine (frame)
open Polynomial
theorem shorter_drop (A : Format) (xs : List A.Val) (n : ℕ) :
    (packList A (xs.drop n)).length≤(packList A xs).length := by
  have e := congrArg List.length (pack_append A (xs.take n) (xs.drop n))
  rw [List.take_append_drop,List.length_append] at e; omega

theorem list_drop (A : Format) : Maps (indexed A) (sequence A) (fun p => p.1.drop p.2) := by
  let Z := indexed A
  let S := dropState A
  let L := sequence A
  let n := fun p : Z.Val => min p.2 p.1.length
  have idx : Maps Z natural Prod.snd := second .. 
  have len : Maps Z natural (fun p => p.1.length) := compose (first ..) (list_length A)
  have N : Maps Z natural n := by
    have sub := apply_operation BitArithmetic.Operation.sub idx (apply_operation BitArithmetic.Operation.sub idx len)
    convert sub using 1
    funext x; exact (Nat.sub_sub_eq_min x.2 x.1.length).symm
  have cap (x : Z.Val) : n x≤(Z.bits x).length := by
    change min x.2 x.1.length≤(frame (packList A x.1) (Encoding.uint x.2)).length
    rw [frame_length]; apply (Nat.min_le_right ..).trans; have := item_count_bound A x.1; omega
  have init : Maps Z S (fun x => dropAt A x 0) := pair (identity Z) (pair (first ..) (first ..))
  have cur := compose (second Z (L.pair L)) (second L L)
  let advance := fun s : S.Val => (s.1,s.2.2,s.2.2.tail)
  have F : Maps S S advance := pair (first ..) (pair cur (compose cur (list_tail A)))
  have step (x i) (_ : i≤n x) : advance (dropAt A x i)=dropAt A x (i+1) := by
    simp [advance,dropAt,List.tail_drop]
  have width (x i) (_ : i≤n x) : (S.bits (dropAt A x i)).length≤(6*X+2:ℕ[X]).eval (Z.bits x).length := by
    let v := Z.bits x
    have base : (packList A x.1).length≤v.length := by change _≤(frame (packList A x.1) (Encoding.uint x.2)).length; rw [frame_length]; omega
    have h := (shorter_drop A x.1 i).trans base
    have g := (shorter_drop A x.1 (i-1)).trans base
    change (frame v (frame (packList A (x.1.drop (i-1))) (packList A (x.1.drop i)))).length≤(6*X+2:ℕ[X]).eval v.length
    simp only [frame_length,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  have pad (x) : (Z.bits x).length≤(S.bits (dropAt A x 0)).length := by
    change _≤(frame (Z.bits x) _).length; rw [frame_length]; omega
  have run := initial_iteration Z S (dropAt A) init n N _ F step X (6*X+2) pad (fun x => by simpa using cap x) width
  have out := compose run (compose (second Z (L.pair L)) (first L L))
  convert out using 1
  funext x
  change x.1.drop x.2=x.1.drop (min x.2 x.1.length+1-1)
  simp only [Nat.add_sub_cancel]
  by_cases e : x.2≤x.1.length
  · rw [min_eq_left e]
  · have h : x.1.length≤x.2 := le_of_lt (lt_of_not_ge e)
    rw [min_eq_right h,List.drop_length,List.drop_of_length_le h]

theorem list_item (A : Format) (default : A.Val) :
    Maps (indexed A) A (fun p => (p.1.drop p.2).headD default) :=
  compose (list_drop A) (list_head A default)

theorem list_flat_writer (A B : Format) (row : (A.pair B).Val→Bits) (default : B.Val)
    (F : Maps (A.pair B) raw row) :
    Maps (A.pair (sequence B)) raw (fun p => p.2.flatMap (fun z => row (p.1,z))) := by
  let Z := A.pair (sequence B)
  let base := first Z natural
  let indx := second Z natural
  have elem := compose (pair (compose base (second A (sequence B))) indx) (list_item B default)
  have fn := compose (pair (compose base (first A (sequence B))) elem) F
  have ct := compose (second A (sequence B)) (list_length B)
  have bound (p : Z.Val) : p.2.length≤X.eval (Z.bits p).length := by
    change _≤(X:ℕ[X]).eval (frame (A.bits p.1) (packList B p.2)).length; rw [eval_X,frame_length]
    have := item_count_bound B p.2; omega
  have run := range_writer Z _ fn _ ct X bound
  convert run using 1
  funext p
  change p.2.flatMap _=(List.range p.2.length).flatMap (fun i => row (p.1,(p.2.drop i).headD default))
  have eq (xs : List B.Val) : (List.range xs.length).map (fun i => (xs.drop i).headD default)=xs := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂; simp [h₂,List.headD_eq_head?_getD,List.head?_drop]
  exact (congrArg (List.flatMap (fun z => row (p.1,z))) (eq p.2)).symm.trans (List.flatMap_map _ _ _)

end HYM072.PolynomialMaps
