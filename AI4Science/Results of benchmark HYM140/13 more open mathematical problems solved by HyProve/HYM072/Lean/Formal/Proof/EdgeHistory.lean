import Formal.EdgeHistory
import Formal.Proof.EdgeVisit
import Formal.Proof.StackExtension
import Formal.Proof.GraphSize
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace EdgeHistory
open Encoding StackProgram BitArithmetic LabelReader Polynomial Turing

private theorem empty_lookup (i : ℕ) : VisitedTable.readAt i []=false := by
  induction i <;> simp_all [VisitedTable.readAt]

theorem history_detects_duplicates (es : List EdgeLabel) :
    let s := es.foldl update ([],[])
    (∀ e,VisitedTable.readAt (EdgeVisit.key e.1 e.2) s.1=decide (e∈es)) ∧
    (true∉s.2 ↔ es.Nodup) ∧ s.2.length=es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [empty_lookup]
  | append_singleton es e ih =>
    obtain ⟨look,ok,len⟩ := ih
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,update]
    constructor
    · intro j
      rw [VisitedTable.lookup_insert,look]
      have eq : EdgeVisit.key j.1 j.2=EdgeVisit.key e.1 e.2 ↔ j=e := EdgeVisit.key_injective.eq_iff
      simp [eq,List.mem_append,or_comm]
    · rw [look]
      constructor
      · simp [List.nodup_append,ok,not_or,and_comm]
        intro _; constructor
        · intro he a b hab eq; exact he (eq ▸ hab)
        · intro test he; exact test e.1 e.2 he rfl
      · simp [len]

private theorem fold_edges (es : List EdgeLabel) (tail table flag count : Bits) (N : ℕ)
    (h : ∀ e∈es,e.1≤N ∧ e.2≤N) (hw : (es.flatMap edgeField.write++tail).length≤N) (num : value count=es.length) :
    let f := es.foldl update (table,flag)
    Within (CountedReader.read arithmetic EdgeVisit.visit) ⟨arithmetic.put CountedReader.clean,mem (es.flatMap edgeField.write++tail) count table flag⟩
      ((es.length+1)*(EdgeVisit.cost.eval N+16*count.length+20))
      ⟨arithmetic.put CountedReader.clean,mem tail [] f.1 f.2⟩ := by
  let past := fun j => (es.take j).foldl update (table,flag)
  let text := fun j => (es.drop j).flatMap edgeField.write++tail
  let data := fun j => EdgeVisit.mem (text j) [] [] [] (past j).1 (past j).2
  have body (j : ℕ) (lt : j<value count) : Within EdgeVisit.visit ⟨arithmetic.put CountedReader.clean,data j⟩ (EdgeVisit.cost.eval N)
      ⟨arithmetic.put CountedReader.clean,data (j+1)⟩ := by
    have hj : j<es.length := num ▸ lt
    let e := es[j]
    have he : e∈es := List.getElem_mem ..
    have split : es.drop j=e::es.drop (j+1) := List.drop_eq_getElem_cons hj
    have tailEq : text j=edgeField.write e++text (j+1) := by simp [text,split,List.append_assoc]
    have size : (text j).length≤N := by
      have full := congrArg (fun l : List EdgeLabel => (l.flatMap edgeField.write++tail).length) (List.take_append_drop j es)
      simp only [List.flatMap_append,List.length_append] at full hw
      simp only [text,List.length_append]; omega
    have prev : past (j+1)=update (past j) e := by unfold past; rw [List.take_succ_eq_append_getElem hj,List.foldl_append]; rfl
    have z := EdgeVisit.edge_visit_execution e.1 e.2 N (text (j+1)) (past j).1 (past j).2 (h e he).1 (h e he).2 (tailEq ▸ size)
    dsimp only [data]; rw [tailEq,prev]; exact z
  have r := CountedReader.binary_counted_fold arithmetic EdgeVisit.visit data count (EdgeVisit.cost.eval N) CountedReader.clean body
  simpa [data,past,text,mem,num] using r

theorem while_prefix [DecidableEq K] (k : K) (b : Bool) (n : ℕ) (tail : Bits) (base : K → Bits)
    (v : Ctl) (stop : tail.head?≠some b) :
    Within (whileBit k b) ⟨v,Function.update base k (List.replicate n b++tail)⟩ (2*n+2)
      ⟨arithmetic.put (packBit tail.head?),Function.update base k tail.tail⟩ := by
  let pop := Op.pop k (fun (_ : Ctl) u => arithmetic.put (packBit u))
  let test := fun s : Ctl => s.1.2.1==some b
  have one (w : Bits) (s : Ctl) : Executes (.op pop) ⟨s,Function.update base k w⟩ 1
      ⟨arithmetic.put (packBit w.head?),Function.update base k w.tail⟩ := by
    simpa only [pop,Op.exec,Function.update_self,Function.update_idem] using Executes.step pop ⟨s,Function.update base k w⟩
  have halted : test (arithmetic.put (packBit tail.head?))=false := by simpa [test,arithmetic,packBit] using stop
  have active : test (arithmetic.put (packBit (some b)))=true := by simp [test,arithmetic,packBit]
  induction n generalizing v with
  | zero =>
    exact ⟨2,le_rfl,.seq (m:=1) (n:=1) (one tail v) (.stop halted)⟩
  | succ n ih =>
    let w := List.replicate n b++tail
    obtain ⟨i,hi,run⟩ := ih (arithmetic.put (packBit (some b)))
    cases run with | seq first last =>
      have step := Executes.seq (one (b::w) v) (Executes.again (body:=Program.op pop) (c:=test) active first last)
      rw [List.replicate_succ,List.cons_append]
      exact ⟨_,by omega,step⟩

private theorem count_steps (n : ℕ) (tail : Bits) (v : Ctl) :
    Within readCount ⟨v,mem (uint n++tail) [] [] []⟩ (8*(uint n++tail).length+7)
      ⟨parser.put (UIntReader.payloadState true none),mem tail (payload n).reverse [] []⟩ := by
  obtain ⟨j,hj,r⟩ := UIntReader.read_valid_uint _ [] tail UIntReader.start n (read_uint_code ..)
  simp only [List.append_nil] at r
  have frame (t c : Bits) (s : UIntReader.V) : headPorts.extend ⟨s,UIntReader.tapes t [] c⟩ (fun _ => [])=⟨s,mem t c [] []⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with d|(b|(w|(d|c))) <;> first | rfl | cases d <;> rfl | cases b <;> rfl | cases c <;> rfl
  have ar := register_allocation_execution headPorts (fun _ => []) r
  simp only [frame] at ar
  exact ⟨_,by omega,.seq (.step _ _) (control_state_allocation parser ar)⟩

private theorem split_flags (f : Bits) : ∃ n t,f=List.replicate n false++t ∧ n≤f.length ∧
    t.head?≠some false ∧ t.head?.isNone=decide (true∉f) := by
  induction f with
  | nil => exact ⟨0,[],rfl,le_rfl,by decide,rfl⟩
  | cons b f ih =>
    cases b
    · obtain ⟨n,t,eq,le,ne,ans⟩ := ih
      exact ⟨n+1,t,by simp [List.replicate_succ,←eq],by simp; omega,ne,by simpa using ans⟩
    · exact ⟨0,true::f,rfl,by simp,by simp,by simp⟩

theorem graph_duplicate_test (n : ℕ) (es : List EdgeLabel) (tail : Bits)
    (bound : ∀ e∈es,e.1<n ∧ e.2<n) :
    let w := unarySize n++edgeField.list.write es++tail
    ∃ z j,j≤cost.eval w.length ∧ Executes check ⟨arithmetic.put CountedReader.clean,mem w [] [] []⟩ j z ∧
      z.tapes output=[decide es.Nodup] := by
  let raw := es.flatMap edgeField.write++tail
  let body := uint es.length++raw
  let w := unarySize n++body
  let N := w.length
  let cnt := (payload es.length).reverse
  have eq : unarySize n++edgeField.list.write es++tail=w := by simp [w,body,raw,Encoding.Field.list,List.append_assoc]
  rw [eq]
  have updText (src : Bits) : Function.update (mem [] [] [] []) slot src=mem src [] [] [] := by
    funext i; rcases i with d|(b|(k|(d|c))) <;> first | rfl | cases d <;> rfl | cases b <;> rfl | cases c <;> rfl
  obtain ⟨h,hh,head⟩ := while_prefix slot true n (false::body) (mem [] [] [] []) (arithmetic.put CountedReader.clean) (by simp)
  simp only [List.tail_cons,List.head?_cons,updText] at head
  have hinit : List.replicate n true++false::body=w := by simp [w,unarySize]
  rw [hinit] at head
  obtain ⟨k,hk,read⟩ := count_steps es.length raw (arithmetic.put (packBit (some false)))
  have sz₁ : n≤N ∧ raw.length≤N ∧ body.length≤N ∧ cnt.length≤N := by
    simp [N,w,body,raw,cnt,unarySize,uint]; omega
  have sz₂ : es.length≤N := by
    have lower (l : List EdgeLabel) : l.length≤(l.flatMap edgeField.write).length := by
      induction l with
      | nil => simp
      | cons e l ih => simp [edgeField,Encoding.Field.pair,intField,uint,unarySize] at *; omega
    have := lower es; dsimp only [raw] at sz₁; simp only [List.length_append] at sz₁; omega
  have val : value cnt=es.length := by simp [cnt,word_value_unpack,unpack_payload]
  obtain ⟨i,hi,r⟩ := fold_edges es tail [] [] cnt N (fun e he => ⟨(bound e he).1.le.trans sz₁.1,(bound e he).2.le.trans sz₁.1⟩) sz₁.2.1 val
  let hist := es.foldl update ([],[])
  let base := mem tail [] hist.1 []
  have updFlag (s : Bits) : Function.update base flags s=mem tail [] hist.1 s := by
    funext k; rcases k with b|(b|(k|(d|c))) <;> first | rfl | cases b <;> rfl | cases d <;> rfl | cases c <;> rfl
  obtain ⟨p,t,ht,ple,stop,ans⟩ := split_flags hist.2
  obtain ⟨_,ok,len⟩ := history_detects_duplicates es
  change true∉hist.2 ↔ es.Nodup at ok
  change hist.2.length=es.length at len
  obtain ⟨q,hq,test⟩ := while_prefix flags false p t base (arithmetic.put CountedReader.clean) stop
  rw [←ht,updFlag,updFlag] at test
  have push := Executes.step (Op.push output (fun s : Ctl => s.1.2.1.isNone)) ⟨arithmetic.put (packBit t.head?),mem tail [] hist.1 t.tail⟩
  refine ⟨_,_,?_,.seq head (.seq read (.seq (.step (.load (fun _ => arithmetic.put CountedReader.clean)) _) (.seq r (.seq test push)))),?_⟩
  · change k≤8*body.length+7 at hk
    have ub := Nat.mul_le_mul (Nat.add_le_add_right sz₂ 1) (show EdgeVisit.cost.eval N+16*cnt.length+20≤EdgeVisit.cost.eval N+16*N+20 by omega)
    change _≤cost.eval N
    simp only [cost,eval_add,eval_one,eval_X,eval_mul,eval_ofNat]
    omega
  · change (Function.update (mem tail [] hist.1 t.tail) output (t.head?.isNone::[]) output)=[decide es.Nodup]
    simp [ans,ok]

theorem duplicate_test_machine :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ n (es : List EdgeLabel) tail,
      (∀ e∈es,e.1<n ∧ e.2<n) → g (unarySize n++edgeField.list.write es++tail)=[decide es.Nodup] := by
  let A := {p : ℕ × List EdgeLabel // ∀ e∈p.2,e.1<p.1 ∧ e.2<p.1} × Bits
  let enc := fun a : A => unarySize a.1.val.1++edgeField.list.write a.1.val.2++a.2
  let ans := fun a : A => [decide a.1.val.2.Nodup]
  obtain ⟨g,algo,same⟩ := polynomial_extension_on_encodings check slot output (arithmetic.put CountedReader.clean) cost enc ans (by
    rintro ⟨⟨⟨n,es⟩,he⟩,tail⟩
    obtain ⟨z,j,hj,r,out⟩ := graph_duplicate_test n es tail he
    have eq (w : Bits) : Function.update (fun _ : Reg => []) slot w=mem w [] [] [] := by
      funext i; rcases i with d|(b|(k|(d|c))) <;> first | rfl | cases d <;> rfl | cases b <;> rfl | cases c <;> rfl
    rw [eq]; exact ⟨z,j,hj,r,out⟩)
  exact ⟨g,algo,fun n es tail he => same (⟨(n,es),he⟩,tail)⟩

end EdgeHistory
end HYM072
