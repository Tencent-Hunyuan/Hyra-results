import Formal.ThresholdReader
import Formal.Proof.FractionReader
import Formal.Proof.SourceGap
import Formal.Proof.StateAllocation
import Formal.Proof.ParserRouting
import Formal.Proof.WireLength
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ThresholdReader
open ParserStage StackProgram LabelReader BitArithmetic Encoding Polynomial

private theorem fraction_io (e : WordExpr SourcePort) (second : Bool) (saved : Option Fraction) (w len : Bits) (s : Ctl) :
    ∃ z j,j≤16*w.length+23 ∧ Executes (parse e second) ⟨s,mem e w len (if second then saved else none) none []⟩ j z ∧
      match readFraction w with
      | none => z.state.2.valid=false
      | some (a,t) => z=⟨parser.put (UIntReader.payloadState true none),mem e t len (if second then saved else some a)
          (if second then some a else none) []⟩ := by
  let frame := mem e [] len saved none []
  have lift (a : Option Fraction) (t : Bits) (v : UIntReader.V) :
      (fracPorts e second).extend ⟨v,FractionReader.tapes t [] (a.elim [] (fun q => [q.negative]))
        (a.elim [] (fun q => (payload q.numerator).reverse)) (a.elim [] (fun q => (payload q.denominator).reverse))⟩ frame=
      ⟨v,mem e t len (if second then saved else a) (if second then a else none) []⟩ := by
    unfold Allocation.extend; congr 1; funext k
    rcases k with k|k
    · cases k <;> cases second <;> rfl
    · cases k with
      | input i => cases second <;> cases i <;> rfl
      | output | work => cases second <;> rfl
  obtain ⟨z,j,hj,run,spec⟩ := FractionReader.fraction_reader_linear w UIntReader.start
  have ar := register_allocation_execution (fracPorts e second) frame run
  have entry := lift none w UIntReader.start
  simp only [Option.elim_none,ite_self] at entry
  rw [entry] at ar
  have whole := Executes.seq (Executes.step (Op.load (K:=Reg e) (fun _ : Ctl => parser.put UIntReader.start)) ⟨s,mem e w len (if second then saved else none) none []⟩)
    (control_state_allocation parser ar)
  refine ⟨_,_,by omega,whole,?_⟩
  cases eq : readFraction w with
  | none => change z.state.valid=false; simpa only [eq] using spec
  | some q =>
    obtain ⟨f,t⟩ := q
    simp only [eq] at spec; subst z
    have out := lift (some f) t (UIntReader.payloadState true none)
    change parser.mem _=_
    simp only [Option.elim_some] at out
    rw [out]; rfl

private theorem fraction_sizes (w t : Bits) (f : Fraction) (h : readFraction w=some (f,t)) :
    t.length<w.length ∧ (payload f.numerator).length≤w.length ∧ (payload f.denominator).length≤w.length := by
  rw [fraction_decode_exact w f t h]
  simp [fracField,Fraction.bits,uint,unarySize]; omega

private theorem final_test (e : WordExpr SourcePort) (test : Fraction → Fraction → Bits → Bool)
    (algo : ∀ (a b : Fraction) (size out : Bits) (L : ℕ), (∀ i,(sourceWords a b size i).length≤L) →
      Within e.program ⟨packBit none,BitArithmetic.bank (sourceWords a b size) out⟩ (e.bounds.2.eval L)
        ⟨packBit none,BitArithmetic.bank (sourceWords a b size) (test a b size::out)⟩)
    (a b : Fraction) (size w : Bits) (L : ℕ) (hs : ∀ i,(sourceWords a b size i).length≤L) (s : Ctl) :
    ∃ z j,j≤e.bounds.2.eval L+5 ∧ Executes (last e) ⟨s,mem e w size (some a) (some b) []⟩ j z ∧
    z=⟨if w.isEmpty && test a b size then good else bad,mem e w size (some a) (some b) []⟩ := by
  let q := test a b size
  let t := mem e w size (some a) (some b) []
  have peek : Executes (.op (.peek (.inl Buffer.text) (fun (_ : Ctl) x => arithmetic.put (packBit x)))) ⟨s,t⟩ 1 ⟨arithmetic.put (packBit w.head?),t⟩ := .step _ _
  cases w with
  | cons v w =>
    exact ⟨_,_,by omega,.seq peek (.no rfl (.step _ _)),rfl⟩
  | nil =>
    obtain ⟨j,hj,run⟩ := algo a b size [] L hs
    have frame (o : Bits) (v : Control Bool) : (arithmeticPorts e).extend ⟨v,BitArithmetic.bank (sourceWords a b size) o⟩ t=
        ⟨v,mem e [] size (some a) (some b) o⟩ := by
      unfold Allocation.extend; congr 1; funext k; rcases k with k|k
      · cases k <;> rfl
      · cases k with
        | input i => cases i <;> rfl
        | work | output => rfl
    have ar := register_allocation_execution (arithmeticPorts e) t run
    simp only [frame] at ar
    have pop : Executes (.op (.pop (.inr (.output : Port SourcePort e.workspace)) (fun (_ : Ctl) x => if x.getD false then good else bad)))
        ⟨good,mem e [] size (some a) (some b) [q]⟩ 1 ⟨if q then good else bad,t⟩ := by
      have eq : Function.update (mem e [] size (some a) (some b) [q]) (.inr .output) []=t := by
        funext k; rcases k with k|k <;> first | rfl | cases k <;> rfl
      simpa only [Op.exec,show mem e [] size (some a) (some b) [q] (.inr .output)=[q] by rfl,
        List.head?_cons,List.tail_cons,Option.getD_some,eq] using
        Executes.step (Op.pop (.inr (.output : Port SourcePort e.workspace)) (fun (_ : Ctl) x => if x.getD false then good else bad)) ⟨good,mem e [] size (some a) (some b) [q]⟩
    refine ⟨_,_,by omega,.seq peek (.yes rfl (.seq (.step _ _) (.seq (control_state_allocation arithmetic ar) pop))),?_⟩
    rfl

theorem threshold_test_stage (test : Fraction → Fraction → Bits → Bool) (e : WordExpr SourcePort)
    (algo : ∀ (a b : Fraction) (size out : Bits) (L : ℕ), (∀ i,(sourceWords a b size i).length≤L) →
      Within e.program ⟨packBit none,BitArithmetic.bank (sourceWords a b size) out⟩ (e.bounds.2.eval L)
        ⟨packBit none,BitArithmetic.bank (sourceWords a b size) (test a b size::out)⟩) : Nonempty (Stage (passesTest test)) := by
  let D := e.bounds.2.comp (X+1)+32*X+60
  apply stage_from_program (route e) (passesTest test) (read e) D
  intro c N h
  let w := c Shared.text; let size := c Shared.size
  have hn : w.length≤N := h _
  have hl : size.length≤N := h _
  have entry : (route e).input c=mem e w size none none [] := by
    funext k; rcases k with k|k
    · cases k <;> rfl
    · cases k with
      | input i => cases i <;> rfl
      | output | work => rfl
  rw [entry]
  obtain ⟨z,j,hj,start,spec⟩ := fraction_io e false none w size good
  have bound : D.eval N=e.bounds.2.eval (N+1)+32*N+60 := by simp [D,eval_comp,eval_add,eval_mul]
  cases ea : readFraction w with
  | none =>
    have fail : z.state.2.valid=false := by simpa [ea] using spec
    refine ⟨_,_,by rw [bound]; omega,.seq start (.no fail (.step _ _)),?_⟩
    simp [passesTest,show c Shared.text=w by rfl,ea,Op.exec,bad]
  | some q =>
    obtain ⟨a,t⟩ := q
    simp only [ea,ite_false,Bool.false_eq_true] at spec; subst z
    have sa := fraction_sizes w t a ea
    obtain ⟨z,i,hi,next,s⟩ := fraction_io e true (some a) t size (parser.put (UIntReader.payloadState true none))
    cases eb : readFraction t with
    | none =>
      have fail : z.state.2.valid=false := by simpa [eb] using s
      refine ⟨_,_,by rw [bound]; omega,.seq start (.yes rfl (.seq next (.no fail (.step _ _)))),?_⟩
      simp [passesTest,show c Shared.text=w by rfl,ea,eb,Op.exec,bad]
    | some q =>
      obtain ⟨b,r⟩ := q
      simp only [eb,ite_true] at s; subst z
      have sb := fraction_sizes t r b eb
      have sizes (i : SourcePort) : (sourceWords a b size i).length≤N+1 := by
        cases i <;> simp only [sourceWords,List.length_reverse,List.length_cons,List.length_nil] <;> omega
      obtain ⟨z,l,le,finalRun,eq⟩ := final_test e test algo a b size r (N+1) sizes _
      refine ⟨z,_,by rw [bound]; omega,.seq start (.yes rfl (.seq next (.yes rfl finalRun))),?_⟩
      subst z
      simp only [passesTest,show c Shared.text=w by rfl,show c Shared.size=size by rfl,ea,eb,Option.bind_some,bind,pure]
      cases pass : r.isEmpty && test a b size with
      | false => rfl
      | true =>
        have empty : r=[] := by simpa using (Bool.and_eq_true_iff.mp pass).1
        subst r
        refine ⟨rfl,?_,?_⟩
        · funext i; cases i <;> rfl
        · intro i; cases i <;> first | exact h _ | exact Nat.zero_le _

theorem threshold_pair_stage (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) : Nonempty (Stage (passes Q)) := by
  obtain ⟨e,h⟩ := fixed_source_gap_program Q hq
  exact threshold_test_stage (fun a b size => decide (1≤Q.eval (value size:ℚ)*(b.value-a.value))) e h

theorem fraction_syntax_stage : Nonempty (Stage (passesTest (fun _ _ _ => true))) := by
  let e : WordExpr SourcePort := .constant [true]
  apply threshold_test_stage _ e
  intro a b size out L bound
  exact (word_expression_correct e (sourceWords a b size) L bound out).2.2

end ThresholdReader
end HYM072
