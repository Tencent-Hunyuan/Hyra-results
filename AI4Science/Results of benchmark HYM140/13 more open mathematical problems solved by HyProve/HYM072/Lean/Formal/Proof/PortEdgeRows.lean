import Formal.PortEdgeRows
import Formal.Proof.PortConstruction
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace HYM072.PortEdgeRows
open Encoding

private theorem decode_code (i : Fin (1+n)) :
    localCode ((finOneEquiv.sumCongr (Equiv.refl (Fin n))) (finSumFinEquiv.symm i))=i.val := by
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  rcases x with j|j
  · fin_cases j; rfl
  · rw [Equiv.symm_apply_apply]; rfl

theorem port_label_code (L : PortLists) (S : ℕ) (x : Fin 3 ⊕ PortPins L S) :
    localCode (portLabels L S x)=rawCode L S x := by
  unfold portLabels; simp only [Equiv.trans_apply,decode_code,finCongr_apply,Fin.val_cast]
  rcases x with i|i
  · rfl
  · rcases i with (j|j|j)|(j|j) <;> simp [rawCode,pinCode,pinLabels,Equiv.trans_apply,Sum.elim,
      finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Nat.add_assoc]

theorem rect_mem (u m v n : ℕ) (e : EdgeLabel) : e∈rect u m v n ↔ ∃ (i : Fin m) (j : Fin n),e=(u+i.val,v+j.val) := by
  simp only [rect,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,eq⟩; exact ⟨⟨i,hi⟩,⟨j,hj⟩,eq.symm⟩
  · rintro ⟨i,j,rfl⟩; exact ⟨i,i.isLt,j,j.isLt,rfl⟩

private theorem lines_mem (rev : Bool) (start : ℕ) (l : List (Fin 3)) (e : EdgeLabel) :
    e∈workLines rev start l ↔ ∃ i : Fin l.length,e=if rev then (start+i.val,(l.get i).val) else ((l.get i).val,start+i.val) := by
  simp only [workLines,List.mem_ofFn]; exact exists_congr fun i => eq_comm

theorem rows_membership (L : PortLists) (S : ℕ) (e : EdgeLabel) : e∈rows L S ↔
    ∃ q∈(portWithEdges L S).edges,e=(rawCode L S q.1,rawCode L S q.2) := by
  simp only [rows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,rect_mem,lines_mem,
    Bool.false_eq_true,ite_false,ite_true,portWithEdges,Finset.mem_insert,portCore,mixGraph,Finset.mem_image,Finset.mem_univ,true_and,or_assoc]
  constructor
  · rintro (h|h|⟨i,j,h⟩|⟨i,j,h⟩|⟨i,j,h⟩|⟨i,j,h⟩|⟨i,h⟩|⟨i,h⟩|⟨i,h⟩)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inl (.inl (i,j)),rfl⟩),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inl (.inr (.inl (i,j))),rfl⟩),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inl (.inr (.inr (.inl (i,j)))),rfl⟩),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inl (.inr (.inr (.inr (i,j)))),rfl⟩),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inr (.inl i),rfl⟩),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inr (.inr (.inl i)),rfl⟩),h⟩
    · exact ⟨_,Or.inr (Or.inr ⟨.inr (.inr (.inr i)),rfl⟩),h⟩
  · rintro ⟨q,rfl|rfl|⟨i,rfl⟩,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases i with (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩)|(i|i|i)
      · exact Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i,rfl⟩))))))))

theorem rect_length (u m v n : ℕ) : (rect u m v n).length=m*n := by
  simp [rect,List.length_flatMap,Function.comp_def]

theorem port_rows_length (L : PortLists) (S : ℕ) : (rows L S).length=(portWithEdges L S).edges.card := by
  rw [port_graph_distinct]; simp only [rows,List.length_append,List.length_cons,List.length_nil,rect_length,workLines,
    List.length_ofFn,pinEdgeCount]; ring

end HYM072.PortEdgeRows
