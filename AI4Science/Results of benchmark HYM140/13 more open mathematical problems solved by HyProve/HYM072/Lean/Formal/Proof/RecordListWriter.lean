import Formal.RecordBounds
import Formal.Proof.RecordBounds
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

private theorem remaining_width (p : Bool) (xs : List EdgeLabel) (r : Bits) (B : ℕ) (h : (xs.flatMap (entryBytes p)++r).length≤B) (j : ℕ) :
    (remainder p xs r j).length≤B := by
  have e := congrArg (fun l : List EdgeLabel => (l.flatMap (entryBytes p)).length) (List.take_append_drop j xs)
  simp only [List.flatMap_append,List.length_append] at e
  simp only [remainder,List.length_append] at h ⊢; omega

private theorem parsed_width (p : Bool) (b : Bank) (r : Bits) (e : EdgeLabel) (B : ℕ) (w : widths b B) (len : r.length≤B)
    (u : (wordNat e.1).length≤B) (v : (wordNat e.2).length≤B) : widths (recordView p b r e) B := by
  have t := widths_write b (key .text) r B w len
  have l := widths_write (cursor b r) (workKey .u) (wordNat e.1) B t u
  cases p with
  | false => exact l
  | true => exact widths_write _ _ _ _ l v

theorem record_list_writer (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (K k n B : ℕ) (b : Bank) (xs : List EdgeLabel) (rest cnt : Bits),
    value cnt=xs.length → cnt.length≤B → xs.length≤B → n≤B → K≤B → (xs.flatMap (entryBytes p)++rest).length≤B →
    widths b B → availableTiles K k b → value (b (workKey .k))=K → nextFree b≤B →
    (∀ e∈xs,e.1≤B ∧ e.2≤B) → edgeCaps (forwardRows K k (nextFree b) (jobPrefix p n K xs)) B →
    b (workKey .u)=[] → b (workKey .v)=[] →
    Runs a (state (cursor (recordBase p n K k b []) (xs.flatMap (entryBytes p)++rest)) cnt 0 0)
      (start (cursor (recordBase p n K k b xs) rest)) (P.eval B) := by
  obtain ⟨body,F,step⟩ := record_action p
  obtain ⟨a,P,fold⟩ := plain_label_fold p body F
  refine ⟨a,P.comp recordBound,?_⟩
  intro K k n B b xs rest cnt value len num nodes scale raw sz tiles kval top labels caps u v
  let W := recordBound.eval B
  let banks (j : ℕ) := recordBase p n K k b (xs.take j)
  have large : B+1≤W := by simp only [W,recordBound,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  have wb (j : ℕ) : widths (banks j) W := record_prefix_width p n K k B b xs j nodes num labels sz top caps
  have txt (j : ℕ) : (remainder p xs rest j).length≤W := (remaining_width _ _ _ _ raw _).trans (by omega)
  have all := fits_stream_from_caps K k b (jobPrefix p n K xs) B sz top caps
  have sBound : B*(4*(B+1)+6)+B+1≤W := by
    simp only [W,recordBound,streamBound,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; omega
  have each (j : ℕ) (lt : j<xs.length) :
      Runs body (start (recordView p (banks j) (remainder p xs rest (j+1)) xs[j]))
        (start (recordView p (banks (j+1)) (remainder p xs rest (j+1)) xs[j])) (F.eval W) := by
    let pre := xs.take j
    let x := xs[j]
    let rest' := remainder p xs rest (j+1)
    let mid := recordView p (banks j) rest' x
    let jobs := jobPrefix p n K pre
    let group := groupJobs p n K pre.length x
    obtain ⟨tail,eq⟩ := prefix_job_split p n K xs (j+1)
    rw [List.take_succ_eq_append_getElem lt,job_prefix_step] at eq
    have sub := all
    rw [eq,List.append_assoc] at sub
    have sub' := (fits_split K k (advance K k b jobs) group tail _ (fits_split K k b jobs (group++tail) _ sub).2).1.2
    have coord : nextFree mid=nextFree (advance K k b jobs) := by cases p <;> rfl
    have next : nextFree mid≤W := by rw [coord,advance_cursor]; omega
    have ran : edgeCaps (forwardRows K k (nextFree mid) group) W := by
      rw [coord]; exact ⟨sub'.1.trans sBound,fun e h => ⟨(sub'.2 e h).1.trans sBound,(sub'.2 e h).2.trans sBound⟩⟩
    obtain ⟨l,r⟩ := labels x (List.getElem_mem lt)
    have width := parsed_width p (banks j) rest' x W (wb _) (txt _) ((canonical_nat_width _).trans (by omega)) ((canonical_nat_width _).trans (by omega))
    have s := step K k n W b pre x rest' tiles kval (by omega) next ran width
    simpa only [banks,List.take_succ_eq_append_getElem lt,pre,x,rest'] using s
  have r := fold xs rest cnt banks W value (by omega) (by omega)
    (fun j _ => widths_write _ _ _ _ (wb j) (txt j)) each (by intro j _; cases p <;> exact ⟨u,v⟩)
  simpa only [eval_comp,banks,W,List.take_zero,List.take_length] using r

end HYM072.AssemblyInput
