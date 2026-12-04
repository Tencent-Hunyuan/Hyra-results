import Formal.PortRectangles
import Formal.Proof.PortEdgeRows
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortEdgeRows
open Encoding

theorem rect_index (r : Rectangle ℕ) : r.edges=(List.range r.count).map r.entry := by
  obtain ⟨u,m,v,n⟩ := r
  change rect u m v n=(List.range (m*n)).map (fun i => (u+i/n,v+i%n))
  induction m with
  | zero => simp [rect]
  | succ m ih =>
    change (List.range (m+1)).flatMap _=_
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.succ_mul,List.range_add,List.map_append,←ih,List.map_map]
    congr 1
    apply List.map_congr_left; intro j hj
    have lt := List.mem_range.mp hj
    have eq : (m*n+j)/n=m := by rw [Nat.mul_comm m n,Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt,add_zero]
    simp [Function.comp_def,eq,Nat.mul_add_mod_of_lt lt]

private theorem line_cons (rev : Bool) (p : ℕ) (x : Fin 3) (xs : List (Fin 3)) :
    workLines rev p (x::xs)=(if rev then (p,x.val) else (x.val,p))::workLines rev (p+1) xs := by
  unfold workLines; rw [List.ofFn_succ]; simp only [Fin.val_zero,Nat.add_zero,List.get_cons_zero,List.get_cons_succ,Fin.val_succ]
  congr 1; apply congrArg List.ofFn; funext i; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem lines_append (rev : Bool) (p : ℕ) (xs ys : List (Fin 3)) :
    workLines rev p (xs++ys)=workLines rev p xs++workLines rev (p+xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [workLines]
  | cons x xs ih =>
    simp only [List.cons_append,line_cons,ih,List.length_cons]; rw [show p+1+xs.length=p+(xs.length+1) by omega]

private theorem line_replicate (rev : Bool) (p n : ℕ) (w : Fin 3) :
    workLines rev p (List.replicate n w)=if rev then rect p n w.val 1 else rect w.val 1 p n := by
  have eq (k : ℕ) (a : ℕ) : workLines rev a (List.replicate k w)=
      (List.range k).map (fun i => if rev then (a+i,w.val) else (w.val,a+i)) := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,line_cons,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
      simp only [Nat.add_zero]; congr 1; apply List.map_congr_left; intro i _; simp [Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  rw [eq]; cases rev <;> simp [rect,List.range_one,Function.comp_def]; exact List.map_eq_flatMap

theorem rectangular_port_rows (s : PortSettings) (e S : ℕ) :
    (rectangles (·+·) id (actualCounts s e S)).flatMap Rectangle.edges=rows (portLists s e) S := by
  simp only [rectangles,actualCounts,id_eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,Rectangle.edges,rows,portLists,
    lines_append,line_replicate,List.length_append,List.length_replicate,Bool.false_eq_true,ite_true,ite_false,Fin.val_zero,
    List.append_assoc,Nat.add_assoc]
  rfl

theorem rectangles_indexed (rs : List (Rectangle ℕ)) :
    rs.flatMap Rectangle.edges=(List.range ((rs.map Rectangle.count).sum)).map (atIndex rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.range_add,List.map_append,List.map_map]
    rw [rect_index,ih]; congr 1
    · apply List.map_congr_left; intro j hj; simp [atIndex,List.mem_range.mp hj]
    · apply List.map_congr_left; intro j _; simp [atIndex,Function.comp_def]

end HYM072.PortEdgeRows
