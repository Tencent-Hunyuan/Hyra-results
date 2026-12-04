import Formal.OccurrenceLists
import Formal.Proof.ParserRouting
import Formal.Proof.LabelList
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open StackProgram LabelReader BitArithmetic Encoding

private theorem list_shrinks (p : Bool) (n : ℕ) (w r : Bits) (h : LabelList.residual p n w=some r) :
    r.length<w.length := by
  cases u : readUInt w with
  | none => simp [LabelList.residual,u] at h
  | some q =>
    obtain ⟨k,t⟩ := q
    have lt := (decoded_bounds t k w u).1
    have h' : CountedReader.skip (LabelReader.residual p n) k t=some r := by simpa [LabelList.residual,u] using h
    have size := CountedReader.skip_consumption _ (label_reader_consumes p n) k t r h'
    omega

theorem occurrence_list_stage (p : Bool) : Nonempty (Stage (listStep p)) := by
  apply stage_from_program (listRouting p) (listStep p) (LabelList.read p) (LabelList.budget p)
  intro c N h
  obtain ⟨z,j,hj,run,spec⟩ := LabelList.counted_labels_execution p (c .text) (c .vertices) good N (h _) (h _)
  have eq : (listRouting p).input c=LabelList.tapes p (c .text) (c .vertices) [] := by
    funext k
    rcases k with i|(i|i)
    · cases i <;> rfl
    · cases i <;> rfl
    · cases i with
      | input l => cases l <;> rfl
      | work | output => rfl
  refine ⟨z,j,hj,eq ▸ run,?_⟩
  cases e : LabelList.residual p (value (c .vertices)) (c .text) with
  | none => simpa [listStep,e,bad] using spec
  | some t =>
    simp only [e] at spec; subst z
    simp only [listStep,e,Option.map_some]
    refine ⟨rfl,?_,?_⟩
    · funext i; cases i <;> rfl
    · intro i; cases i with
      | text => exact (list_shrinks _ _ _ _ e).le.trans (h _)
      | vertices | size => exact h _

end ParserStage
end HYM072
