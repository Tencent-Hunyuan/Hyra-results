import Formal.BinaryWriter
import Formal.Proof.StackProgram
import Formal.Proof.Encoding
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BinaryWriter
open StackProgram Turing Encoding
private theorem weaken {p : Cmd} {s t : Mem} {i j : ℕ} (h : Steps p s i t) (le : i≤j) : Steps p s j t := by
  obtain ⟨m,hm,run⟩ := h; exact ⟨m,hm.trans le,run⟩
private theorem single (op : Op Slot V) (s : Mem) : Steps (.op op) s 1 (op.exec s) := ⟨1,le_rfl,.step ..⟩
private theorem join {p q : Cmd} {s t u : Mem} {m n : ℕ} (h : Steps p s m t) (k : Steps q t n u) :
    Steps (.seq p q) s (m+n) u := by
  obtain ⟨i,le,run⟩ := h; obtain ⟨j,le',run'⟩ := k; exact ⟨i+j,Nat.add_le_add le le',.seq run run'⟩

private theorem end_drain (k : Slot) (pred : V→Bool) (body : Cmd) (s : Mem)
    (stop : pred ((pop k).exec s).state=false) :
    Steps (drain k pred body) s 2 ((pop k).exec s) := by
  exact ⟨2,le_rfl,.seq (.step ..) (.stop stop)⟩
private theorem more_drain (k : Slot) (pred : V→Bool) (body : Cmd) (s t u : Mem) (m n : ℕ)
    (active : pred ((pop k).exec s).state=true) (h : Steps body ((pop k).exec s) m t)
    (rest : Steps (drain k pred body) t n u) : Steps (drain k pred body) s (m+n+2) u := by
  obtain ⟨i,ile,run⟩ := h; obtain ⟨j,jle,tail⟩ := rest
  cases tail with
  | seq first last =>
    cases first
    refine ⟨_,?_,.seq (.step ..) (.again active (.seq run (.step ..)) last)⟩
    omega

private theorem update_input (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.input l=tapes l d c o := by funext k; cases k <;> rfl
private theorem update_counter (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.counter l=tapes x l c o := by funext k; cases k <;> rfl
private theorem update_scratch (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.scratch l=tapes x d l o := by funext k; cases k <;> rfl
private theorem update_output (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.output l=tapes x d c l := by funext k; cases k <;> rfl
private theorem read_i (x d c o : List Bool) : tapes x d c o .input=x := rfl
private theorem read_c (x d c o : List Bool) : tapes x d c o .counter=d := rfl
private theorem read_s (x d c o : List Bool) : tapes x d c o .scratch=c := rfl
private theorem read_o (x d c o : List Bool) : tapes x d c o .output=o := rfl
attribute [local simp] read_i read_c read_s read_o update_input update_counter update_scratch update_output

private theorem clear_scratch (k : ℕ) (x d o : List Bool) (v : V) :
    Steps (drain .scratch Option.isSome (put .counter false)) ⟨v,tapes x d (List.replicate k false) o⟩
      (3*k+2) ⟨none,tapes x (List.replicate k false++d) [] o⟩ := by
  induction k generalizing v d with
  | zero => simpa [Op.exec,pop] using end_drain .scratch Option.isSome (put .counter false) ⟨v,tapes x d [] o⟩ rfl
  | succ k ih =>
    have rest := ih (false::d) (some false)
    have run := more_drain .scratch Option.isSome (put .counter false)
      ⟨v,tapes x d (false::List.replicate k false) o⟩ ⟨some false,tapes x (false::d) (List.replicate k false) o⟩
      _ 1 _ rfl (by simpa [Op.exec,pop,put] using single (.push .counter (fun _ => false)) ⟨some false,tapes x d (List.replicate k false) o⟩) rest
    rw [show 1+(3*k+2)+2=3*(k+1)+2 by omega] at run
    rw [← List.replicate_succ] at run
    simpa only [List.replicate_succ' (n:=k),List.append_assoc,List.singleton_append] using run

private theorem scan_increment (d : List Bool) (k : ℕ) (x o : List Bool) (v : V) :
    ∃ j r, j≤d.length ∧ List.replicate j false++true::r=incLE d ∧
      Steps (drain .counter (fun v => v.getD false) (put .scratch false))
        ⟨v,tapes x d (List.replicate k false) o⟩ (3*d.length+2)
        ⟨d[j]?,tapes x r (List.replicate (k+j) false) o⟩ := by
  induction d generalizing k v with
  | nil =>
    refine ⟨0,[],by simp,rfl,?_⟩
    simpa [Op.exec,pop] using end_drain .counter (fun v => v.getD false) (put .scratch false) ⟨v,tapes x [] (List.replicate k false) o⟩ rfl
  | cons b d ih =>
    cases b with
    | false =>
      refine ⟨0,d,by simp,rfl,?_⟩
      apply weaken _ (show 2≤3*(false::d).length+2 by omega)
      simpa [Op.exec,pop] using end_drain .counter (fun v => v.getD false) (put .scratch false) ⟨v,tapes x (false::d) (List.replicate k false) o⟩ rfl
    | true =>
      obtain ⟨j,r,len,eq,rec⟩ := ih (k+1) (some true)
      refine ⟨j+1,r,by simp; omega,by simp [incLE,List.replicate_succ,eq],?_⟩
      have run := more_drain .counter (fun v => v.getD false) (put .scratch false) ⟨v,tapes x (true::d) (List.replicate k false) o⟩
        ⟨some true,tapes x d (List.replicate (k+1) false) o⟩ _ 1 _ rfl (by
          simpa [Op.exec,pop,put,List.replicate_succ] using single (.push .scratch (fun _ => false)) ⟨some true,tapes x d (List.replicate k false) o⟩) rec
      rw [show 1+(3*d.length+2)+2=3*(true::d).length+2 by simp; omega] at run
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using run

theorem binary_increment_execution (d x o : List Bool) (v : V) :
    Steps incBinary ⟨v,tapes x d [] o⟩ (6*d.length+5) ⟨none,tapes x (incLE d) [] o⟩ := by
  obtain ⟨j,r,len,eq,first⟩ := scan_increment d 0 x o v
  simp only [Nat.zero_add,List.replicate_zero] at first
  have write := single (.push .counter (fun _ => true)) ⟨d[j]?,tapes x r (List.replicate j false) o⟩
  simp only [Op.exec,read_c,update_counter] at write
  have run := join first (join write (clear_scratch j x (true::r) o d[j]?))
  rw [eq] at run; exact weaken run (by omega)
theorem increment_binary_digits (n : ℕ) : incLE n.bits=(n+1).bits := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp [incLE]
  | one => decide
  | bit b n h ih =>
    cases b with
    | false => change incLE (2*n).bits=(2*n+1).bits; simp [Nat.bit0_bits n h,incLE]
    | true =>
      change incLE (2*n+1).bits=(2*n+1+1).bits
      rw [Nat.bit1_bits,show 2*n+1+1=2*(n+1) by omega,Nat.bit0_bits _ (by omega)]
      simp [incLE,ih]
theorem digits_length (n : ℕ) : n.bits.length≤n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have len (ds : List Bool) : (incLE ds).length≤ds.length+1 := by
      induction ds with
      | nil => decide
      | cons b ds ih => cases b <;> simp [incLE] <;> omega
    rw [← increment_binary_digits]; exact (len _).trans (by omega)
private theorem next_count (x o : List Bool) (n : ℕ) (v : V) :
    Steps countInput ⟨v,tapes x n.bits [] o⟩ (x.length*(6*(n+x.length)+7)+2)
      ⟨none,tapes [] (n+x.length).bits [] o⟩ := by
  induction x generalizing n v with
  | nil => simpa [pop,Op.exec,countInput] using end_drain .input Option.isSome incBinary ⟨v,tapes [] n.bits [] o⟩ rfl
  | cons b x ih =>
    have inc := binary_increment_execution n.bits x o (some b)
    rw [increment_binary_digits] at inc
    have step : Steps incBinary ((pop .input).exec ⟨v,tapes (b::x) n.bits [] o⟩) (6*n.bits.length+5) ⟨none,tapes x (n+1).bits [] o⟩ := by
      simpa [Op.exec,pop] using inc
    have run := more_drain .input Option.isSome incBinary _ _ _ _ _ rfl step (ih (n+1) none)
    rw [show n+1+x.length=n+(b::x).length by simp; omega] at run
    apply weaken run
    have len := digits_length n
    simp only [List.length_cons]; nlinarith only [len]

theorem count_input_execution (w out : List Bool) (v : V) :
    Steps countInput ⟨v,tapes w [] [] out⟩ (w.length*(6*w.length+7)+2)
      ⟨none,tapes [] w.length.bits [] out⟩ := by
  simpa using next_count w out 0 v

private theorem prefix_acc (w o : Bits) (n : ℕ) (v : V) :
    ∃ (k : ℕ) (tail : Bits) (sentinel : Option Bool), k≤w.length ∧
      Steps countPrefix ⟨v,tapes w n.bits [] o⟩ (w.length*(6*(n+w.length)+7)+2)
        ⟨sentinel,tapes tail (n+k).bits [] o⟩ ∧
      (match readUnary w with | none => sentinel=none | some (i,t) => k=i ∧ tail=t ∧ sentinel=some false) := by
  induction w generalizing n v with
  | nil =>
    refine ⟨0,[],none,by simp,?_,rfl⟩
    simpa [Op.exec,pop,countPrefix] using end_drain .input (fun q => q.getD false) incBinary ⟨v,tapes [] n.bits [] o⟩ rfl
  | cons b w ih =>
    cases b with
    | false =>
      refine ⟨0,w,some false,by simp,?_,rfl,rfl,rfl⟩
      apply weaken _ (by omega : 2≤(false::w).length*(6*(n+(false::w).length)+7)+2)
      simpa [Op.exec,pop,countPrefix] using end_drain .input (fun q => q.getD false) incBinary ⟨v,tapes (false::w) n.bits [] o⟩ rfl
    | true =>
      obtain ⟨k,t,b,hk,bound,spec⟩ := ih (n+1) none
      have inc := binary_increment_execution n.bits w o (some true)
      rw [increment_binary_digits] at inc
      have one : Steps incBinary ((pop .input).exec ⟨v,tapes (true::w) n.bits [] o⟩) (6*n.bits.length+5) ⟨none,tapes w (n+1).bits [] o⟩ := by simpa [pop,Op.exec] using inc
      have run := more_drain .input (fun q => q.getD false) incBinary _ _ _ _ _ rfl one bound
      refine ⟨k+1,t,b,by simpa using hk,?_,?_⟩
      · rw [show n+1+k=n+(k+1) by omega] at run
        apply weaken run; have size := digits_length n
        simp only [List.length_cons]; nlinarith only [size]
      · cases c : readUnary w with
        | none => simpa [readUnary,c] using spec
        | some q =>
          obtain ⟨i,s⟩ := q
          simp only [c] at spec; obtain ⟨rfl,rfl,rfl⟩ := spec
          simp [readUnary,c]

theorem unary_header_reader (w o : Bits) (v : V) :
    ∃ (k : ℕ) (t : Bits) (s : Option Bool), k≤w.length ∧
      Steps countPrefix ⟨v,tapes w [] [] o⟩ (w.length*(6*w.length+7)+2) ⟨s,tapes t k.bits [] o⟩ ∧
      headerResult w k t s := by
  obtain ⟨k,t,s,le,run,spec⟩ := prefix_acc w o 0 v
  refine ⟨k,t,s,le,by simpa only [Nat.zero_add,Nat.zero_bits] using run,?_⟩
  cases eq : readUnary w <;> simpa [headerResult,eq] using spec

private theorem to_output (d x o : List Bool) (k : ℕ) (v : V) :
    Steps (drain .counter Option.isSome (.seq (save .output) (put .scratch true)))
      ⟨v,tapes x d (List.replicate k true) o⟩ (4*d.length+2)
      ⟨none,tapes x [] (List.replicate (k+d.length) true) (d.reverse++o)⟩ := by
  induction d generalizing v o k with
  | nil => simpa [Op.exec,pop] using end_drain .counter Option.isSome (.seq (save .output) (put .scratch true)) ⟨v,tapes x [] (List.replicate k true) o⟩ rfl
  | cons b d ih =>
    have step := join (single (.push .output (fun v : V => v.getD false)) ⟨some b,tapes x d (List.replicate k true) o⟩)
      (single (.push .scratch (fun _ => true)) _)
    simp [Op.exec] at step
    have h := more_drain .counter Option.isSome (.seq (save .output) (put .scratch true))
      ⟨v,tapes x (b::d) (List.replicate k true) o⟩ ⟨some b,tapes x d (List.replicate (k+1) true) (b::o)⟩
      _ 2 _ rfl (by simpa [Op.exec,pop,save,put,List.replicate_succ] using step) (ih (b::o) (k+1) (some b))
    rw [show 2+(4*d.length+2)+2=4*(b::d).length+2 by simp; omega] at h
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private theorem prefix_output (k : ℕ) (x d o : List Bool) (v : V) :
    Steps (drain .scratch Option.isSome (put .output true)) ⟨v,tapes x d (List.replicate k true) o⟩
      (3*k+2) ⟨none,tapes x d [] (List.replicate k true++o)⟩ := by
  induction k generalizing v o with
  | zero => simpa [Op.exec,pop] using end_drain .scratch Option.isSome (put .output true) ⟨v,tapes x d [] o⟩ rfl
  | succ k ih =>
    have run := more_drain .scratch Option.isSome (put .output true)
      ⟨v,tapes x d (true::List.replicate k true) o⟩ ⟨some true,tapes x d (List.replicate k true) (true::o)⟩
      _ 1 _ rfl (by simpa [Op.exec,pop,put] using single (.push .output (fun _ => true)) ⟨some true,tapes x d (List.replicate k true) o⟩) (ih (true::o) (some true))
    rw [show 1+(3*k+2)+2=3*(k+1)+2 by omega] at run
    rw [← List.replicate_succ] at run
    simpa only [List.replicate_succ' (n:=k),List.append_assoc,List.singleton_append] using run
theorem normalized_payload (n : ℕ) : (if n.bits.isEmpty then [false] else n.bits).reverse=payload n := by
  by_cases h : n=0
  · subst n; simp [payload]
  · have notNil : n.bits≠[] := by
      intro eq; have dig := Nat.digits_two_eq_bits n
      rw [eq,List.map_nil] at dig
      exact h (Nat.digits_eq_nil_iff_eq_zero.mp dig)
    have comp : (fun b : Bool => (cond b 1 0 : ℕ) == 1)=id := by funext b; cases b <;> rfl
    simp [payload,h,notNil,Nat.digits_two_eq_bits,List.map_map,Function.comp_def]
    have same : (fun x : Bool => (if x=true then 1 else 0 : ℕ) == 1)=id := by funext x; cases x <;> rfl
    simp [same]

theorem encode_counter_steps (n : ℕ) (out : Bits) (v : V) :
    Steps encodeCounter ⟨v,tapes [] n.bits [] out⟩ (7*(n.bits.length+1)+8)
      ⟨none,tapes [] [] [] (uint n++out)⟩ := by
  let ds := n.bits
  let digits := if ds.isEmpty then [false] else ds
  let st : Mem := ⟨v,tapes [] ds [] out⟩
  let cmd := Program.branch Option.isNone (put .counter false) (.op (.load id))
  have prep : Steps (.seq (.op (.peek .counter (fun _ b => b))) cmd) st 3
      ⟨ds.head?,tapes [] digits [] out⟩ := by
    apply join (n:=2) (single _ _)
    change Steps cmd ⟨ds.head?,tapes [] ds [] out⟩ 2 _
    cases h : ds with
    | nil =>
      refine ⟨2,le_rfl,.yes rfl ?_⟩
      simpa [put,Op.exec,digits,h] using Executes.step (Op.push Slot.counter (fun _ : V => false)) ⟨none,tapes [] [] [] out⟩
    | cons b t =>
      refine ⟨2,le_rfl,.no rfl ?_⟩
      simpa [Op.exec,digits,h] using Executes.step (Op.load (K:=Slot) (id : V→V)) ⟨some b,tapes [] (b::t) [] out⟩
  have write := to_output digits [] out 0 ds.head?
  simp only [List.replicate_zero,Nat.zero_add] at write
  have mark := single (.push .output (fun _ => false)) ⟨none,tapes [] [] (List.replicate digits.length true) (digits.reverse++out)⟩
  simp only [Op.exec,read_o,update_output] at mark
  have finish := prefix_output digits.length [] [] (false::(digits.reverse++out)) none
  have main := join prep (join write (join mark finish))
  have eq : digits.reverse=payload n := normalized_payload n
  have sz : digits.length=(payload n).length := by rw [← eq,List.length_reverse]
  have len : digits.length≤n.bits.length+1 := by
    unfold digits; split_ifs
    · simp
    · simp [ds]
  have form : List.replicate digits.length true ++ false::(digits.reverse++out)=uint n++out := by simp [uint,unarySize,sz,eq,List.append_assoc]
  rw [form] at main; apply weaken main
  omega

theorem unary_to_uint_steps (w out : List Bool) (v : V) :
    Steps encode ⟨v,tapes w [] [] out⟩ (20*(w.length+1)^2+8) ⟨none,tapes [] [] [] (uint w.length++out)⟩ := by
  have count := next_count w out 0 v
  simp only [Nat.zero_bits,Nat.zero_add] at count
  have run := join count (encode_counter_steps w.length out none)
  exact weaken run (by nlinarith only [digits_length w.length])

private theorem reverse_input (w d a out : Bits) (v : V) :
    Steps (drain .input Option.isSome (save .scratch)) ⟨v,tapes w d a out⟩
      (3*w.length+2) ⟨none,tapes [] d (w.reverse++a) out⟩ := by
  induction w generalizing a v with
  | nil => simpa [pop,Op.exec] using end_drain .input Option.isSome (save .scratch) ⟨v,tapes [] d a out⟩ rfl
  | cons b w ih =>
    have run := more_drain .input Option.isSome (save .scratch) ⟨v,tapes (b::w) d a out⟩
      ⟨some b,tapes w d (b::a) out⟩ _ 1 _ rfl
      (by simpa [Op.exec,pop,save] using single (.push .scratch (fun s : V => s.getD false)) ⟨some b,tapes w d a out⟩)
      (ih (b::a) (some b))
    rw [show 1+(3*w.length+2)+2=3*(b::w).length+2 by simp; omega] at run
    simpa [List.append_assoc] using run

private theorem next_digit (b : Bool) (n : ℕ) (w out : Bits) :
    ∃ s, Steps appendDigit ⟨some b,tapes [] n.bits w out⟩ 4 ⟨s,tapes [] (2*n+b.toNat).bits w out⟩ := by
  cases b
  · by_cases z : n=0
    · subst n; exact ⟨none,_,le_rfl,.no rfl (.seq (.step ..) (.no rfl (.step ..)))⟩
    · have nz : n.bits≠[] := by
        intro eq
        have e := Nat.digits_two_eq_bits n
        rw [eq,List.map_nil] at e
        exact z (Nat.digits_eq_nil_iff_eq_zero.mp e)
      have someHead : n.bits.head?.isSome=true := by cases h : n.bits <;> simp_all
      simp only [Bool.toNat_false,Nat.add_zero,Nat.bit0_bits _ z]
      have pushRun := Executes.step (Op.push Slot.counter (fun _ : V => false)) ⟨n.bits.head?,tapes [] n.bits w out⟩
      simp only [Op.exec,read_c,update_counter] at pushRun
      refine ⟨n.bits.head?,4,le_rfl,.no rfl ?_⟩
      apply Executes.seq (m:=1) (n:=2) (t:=⟨n.bits.head?,tapes [] n.bits w out⟩)
      · exact .step (Op.peek Slot.counter (fun _ : V => fun v => v)) _
      · apply Executes.yes (n:=1) someHead
        exact pushRun
  · simp only [Bool.toNat_true,Nat.bit1_bits]
    have run := Executes.step (Op.push Slot.counter (fun _ : V => true)) ⟨some true,tapes [] n.bits w out⟩
    exact ⟨some true,2,by decide,.yes rfl (by simpa [Op.exec,put] using run)⟩

private theorem canonical_digits (w : Bits) (n : ℕ) (out : Bits) (v : V) :
    let f := fun (a : ℕ) (b : Bool) => 2*a+b.toNat
    Steps (drain .scratch Option.isSome appendDigit) ⟨v,tapes [] n.bits w out⟩
      (6*w.length+2) ⟨none,tapes [] (w.foldl f n).bits [] out⟩ := by
  induction w generalizing n v with
  | nil => simpa [Op.exec,pop] using end_drain .scratch Option.isSome appendDigit ⟨v,tapes [] n.bits [] out⟩ rfl
  | cons b w ih =>
    obtain ⟨s,one⟩ := next_digit b n w out
    have run := more_drain .scratch Option.isSome appendDigit ⟨v,tapes [] n.bits (b::w) out⟩
      ⟨s,tapes [] (2*n+b.toNat).bits w out⟩ _ 4 _ rfl (by simpa [Op.exec,pop] using one) (ih (2*n+b.toNat) s)
    rw [show 4+(6*w.length+2)+2=6*(b::w).length+2 by simp; omega] at run
    exact run

private theorem fold_value (w : Bits) (n : ℕ) :
    w.reverse.foldl (fun (a : ℕ) (b : Bool) => 2*a+b.toNat) n=BitArithmetic.value w+2^w.length*n := by
  induction w with
  | nil => simp [BitArithmetic.value]
  | cons b w ih => simp [List.foldl_append,ih,BitArithmetic.value,pow_succ]; ring

theorem word_uint_serialization (w out : Bits) (v : V) :
    Steps encodeWord ⟨v,tapes w [] [] out⟩ (17*(w.length+1)+12)
      ⟨none,tapes [] [] [] (uint (BitArithmetic.value w)++out)⟩ := by
  have rev := reverse_input w [] [] out v
  simp only [List.append_nil] at rev
  have canon := canonical_digits w.reverse 0 out none
  simp only [List.length_reverse,Nat.zero_bits,fold_value,Nat.mul_zero,Nat.add_zero] at canon
  have run := join rev (join canon (encode_counter_steps (BitArithmetic.value w) out none))
  have len : (BitArithmetic.value w).bits.length≤w.length := by
    clear run rev canon
    induction w with
    | nil => simp [BitArithmetic.value]
    | cons b w ih =>
      cases b
      · by_cases h : BitArithmetic.value w=0
        · simp [BitArithmetic.value,h]
        · simpa [BitArithmetic.value,Nat.bit0_bits _ h] using ih
      · simpa [BitArithmetic.value,Nat.add_comm 1,Nat.bit1_bits] using ih
  exact weaken run (by omega)

theorem uint_writer_polynomial : Nonempty (TM2ComputableInPolyTime (fun x : List Bool => x) id (fun w => uint w.length)) := by
  let tm := machine encode Slot.input Slot.output none
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 20*(Polynomial.X+1)^2+8
    outputsFun := ?_ }⟩
  intro w
  have start : (initList tm w).stk=tapes w [] [] [] := by funext k; cases k <;> rfl
  have stop (o : List Bool) : (haltList tm o).stk=tapes [] [] [] o := by funext k; cases k <;> rfl
  apply Classical.choice
  obtain ⟨steps,bound,run⟩ := unary_to_uint_steps w [] none
  simp only [List.append_nil] at run
  rw [← start,← stop] at run
  have result := (stack_machine_output encode Slot.input Slot.output none w _ steps _ bound run)
  change Nonempty (TM2OutputsInTime tm (w.map id) (some ((uint w.length).map id)) _)
  simpa [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow] using result
end BinaryWriter
end HYM072
