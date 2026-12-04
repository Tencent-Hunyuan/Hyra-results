import Formal.FractionReader
import Formal.Proof.UIntReader
import Formal.Proof.RegisterProgram
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FractionReader
open StackProgram Encoding
open UIntReader (V payloadState)

private theorem num_frame (w s n d : List Bool) (v : V) :
    (readerPorts false).extend ⟨v,UIntReader.tapes w [] n⟩ (tapes [] [] s [] d)=⟨v,tapes w [] s n d⟩ := by
  unfold Allocation.extend; congr 1; funext i; cases i <;> rfl
private theorem den_frame (w s n d : List Bool) (v : V) :
    (readerPorts true).extend ⟨v,UIntReader.tapes w [] d⟩ (tapes [] [] s n [])=⟨v,tapes w [] s n d⟩ := by
  unfold Allocation.extend; congr 1; funext i; cases i <;> rfl
private theorem up_i (x m s n d y : List Bool) : Function.update (tapes x m s n d) .input y=tapes y m s n d := by funext k; cases k <;> rfl
private theorem up_d (x m s n d y : List Bool) : Function.update (tapes x m s n d) .den y=tapes x m s n y := by funext k; cases k <;> rfl
private theorem up_s (x m s n d y : List Bool) : Function.update (tapes x m s n d) .sign y=tapes x m y n d := by funext k; cases k <;> rfl
private theorem get_i (x m s n d : List Bool) : tapes x m s n d .input=x := rfl
private theorem get_s (x m s n d : List Bool) : tapes x m s n d .sign=s := rfl
private theorem get_d (x m s n d : List Bool) : tapes x m s n d .den=d := rfl
attribute [local simp] up_i up_d up_s get_i get_s get_d

private theorem positive_step (w s n : List Bool) (d : ℕ) (v : V) :
    Executes positiveDen ⟨v,tapes w [] s n (payload d).reverse⟩ 4
      ⟨payloadState (decide (0<d)) none,tapes w [] s n (payload d).reverse⟩ := by
  let ds := (payload d).reverse
  have check (b : Bool) (r : List Bool) (eq : ds=b::r) :
      (b || r.head?.isSome)=decide (0<d) := by
    by_cases h : d=0
    · subst d; change [false]=b::r at eq; simp at eq; simp [eq]
    · have pos := Nat.pos_of_ne_zero h
      rw [decide_eq_true pos]
      cases b with
      | true => rfl
      | false =>
        cases r with
        | cons c cs => rfl
        | nil =>
          have val := unpack_payload d
          change Nat.ofDigits 2 (ds.map Bool.toNat)=d at val
          rw [eq] at val
          exact (h val.symm).elim
  have nonempty : ds≠[] := by
    intro eq; have val := unpack_payload d
    change Nat.ofDigits 2 (ds.map Bool.toNat)=d at val; rw [eq] at val
    obtain rfl : d=0 := val.symm
    contradiction
  obtain ⟨b,r,eq⟩ := List.exists_cons_of_ne_nil nonempty
  change Executes positiveDen ⟨v,tapes w [] s n ds⟩ 4 ⟨_,tapes w [] s n ds⟩
  rw [eq]
  have run := Executes.seq (Executes.step (Op.pop Slot.den (fun (_ : V) x => payloadState false x)) ⟨v,tapes w [] s n (b::r)⟩)
    (Executes.seq (Executes.step (Op.peek Slot.den (fun (u : V) y => payloadState (u.current.getD false || y.isSome) u.current)) _)
    (Executes.seq (Executes.step (Op.push Slot.den (fun (u : V) => u.current.getD false)) _) (Executes.step (Op.load (K:=Slot) (fun (u : V) => payloadState u.valid none)) _)))
  simpa [positiveDen,Op.exec,payloadState,check b r eq] using run

private theorem failed_uint (w : List Bool) (v : V) (h : readUInt w=none) :
    ∃ x u j,j≤8*w.length+6 ∧ Executes UIntReader.read ⟨v,UIntReader.tapes w [] []⟩ j
      ⟨payloadState false none,UIntReader.tapes x [] u⟩ := by
  obtain ⟨ok,ds,rest,j,hj,run,e⟩ := UIntReader.read_uint_in_linear_steps w [] v
  rw [h] at e
  cases ok with
  | true => simp at e
  | false => exact ⟨rest,ds,j,hj,by simpa only [List.append_nil] using run⟩

private theorem parse_den (w : List Bool) (s : Bool) (n : ℕ) (v : V) :
    ∃ z j,j≤8*w.length+11 ∧ Executes readDen ⟨v,tapes w [] [s] (payload n).reverse []⟩ j z ∧
      match readUInt w with
      | none => z.state.valid=false
      | some (d,r) => z=⟨payloadState (decide (0<d)) none,tapes r [] [s] (payload n).reverse (payload d).reverse⟩ := by
  cases h : readUInt w with
  | none =>
    obtain ⟨x,u,j,hj,run⟩ := failed_uint w v h
    have r := register_allocation_execution (readerPorts true) (tapes [] [] [s] (payload n).reverse []) run
    simp only [den_frame] at r
    exact ⟨_,_,by omega,.seq r (.no rfl (.step (.load (fun _ => payloadState false none)) _)),rfl⟩
  | some pair =>
    obtain ⟨d,t⟩ := pair
    obtain ⟨j,hj,run⟩ := UIntReader.read_valid_uint w [] t v d h
    simp only [List.append_nil] at run
    have r := register_allocation_execution (readerPorts true) (tapes [] [] [s] (payload n).reverse []) run
    simp only [den_frame] at r
    exact ⟨_,_,by omega,.seq r (.yes rfl (positive_step ..)),rfl⟩

theorem fraction_reader_linear (w : List Bool) (v : V) :
    ∃ z j,j≤16*w.length+22 ∧ Executes read ⟨v,tapes w [] [] [] []⟩ j z ∧
      match readFraction w with
      | none => z.state.valid=false
      | some (f,r) => z=⟨payloadState true none,tapes r [] [f.negative] (payload f.numerator).reverse (payload f.denominator).reverse⟩ := by
  have pull := Executes.step (Op.pop Slot.input (fun (_ : V) x => payloadState false x)) ⟨v,tapes w [] [] [] []⟩
  simp only [Op.exec,get_i,up_i] at pull
  cases w with
  | nil => exact ⟨_,3,by decide,.seq pull (.no rfl (.step (.load (fun _ => payloadState false none)) _)),rfl⟩
  | cons s w =>
    let state := payloadState false (some s)
    have sign := Executes.step (Op.push Slot.sign (fun (v : V) => v.current.getD false)) ⟨state,tapes w [] [] [] []⟩
    simp only [Op.exec,get_s,up_s] at sign
    cases h : readUInt w with
    | none =>
      obtain ⟨t,u,j,hj,run⟩ := failed_uint w state h
      have r := register_allocation_execution (readerPorts false) (tapes [] [] [s] [] []) run
      simp only [num_frame] at r
      have bad := Executes.seq r (Executes.no (c:=V.valid) (a:=readDen) rfl (Executes.step (Op.load (K:=Slot) (fun _ : V => payloadState false none)) _))
      refine ⟨_,_,?_,.seq pull (.yes rfl (.seq sign bad)),?_⟩
      · simp; omega
      · simp [readFraction,h,Op.exec,payloadState]
    | some pair =>
      obtain ⟨n,t⟩ := pair
      obtain ⟨j,hj,run⟩ := UIntReader.read_valid_uint w [] t state n h
      simp only [List.append_nil] at run
      have r := register_allocation_execution (readerPorts false) (tapes [] [] [s] [] []) run
      simp only [num_frame] at r
      obtain ⟨z,i,hi,dr,spec⟩ := parse_den t s n (payloadState true none)
      refine ⟨z,_,?_,.seq pull (.yes rfl (.seq sign (.seq r (.yes rfl dr)))),?_⟩
      · have e := uint_decode_exact w n t h
        have sz : t.length≤w.length := by rw [e]; simp
        simp; omega
      · cases e : readUInt t with
        | none => simpa [readFraction,h,e] using spec
        | some q =>
          obtain ⟨d,rest⟩ := q
          simp only [e] at spec; subst z
          by_cases valid : 0<d <;> simp [readFraction,h,e,valid,payloadState]

end FractionReader
end HYM072
