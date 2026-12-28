/- Fixed-width S replay with proof-bounded UInt32 cursor and step counter. -/
import V3Fast32SlackUnroll

namespace CDCert.V3.Fast32

 theorem cursor_rem (left : UInt32) (h : left ≠ 0) :
    (left - 1).toNat + 1 = left.toNat := by
  have hn : 0 < left.toNat := by
    have hz : left.toNat ≠ 0 := fun hz => h (UInt32.toNat_inj.mp hz)
    omega
  rw [UInt32.toNat_sub_of_le left 1 (UInt32.le_iff_toNat_le.mpr hn)]
  change left.toNat - 1 + 1 = left.toNat
  omega

 theorem cursor_add (p inc : UInt32) (h : p.toNat + inc.toNat < 2 ^ 32) :
    (p + inc).toNat = p.toNat + inc.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

 theorem cursor_bounds (data : ByteArray) (left p : UInt32)
    (hsz : data.size < 2 ^ 31) (hb : p.toNat + 2 * left.toNat ≤ data.size) (hl : left ≠ 0) :
    p.toNat < data.size ∧ (p + 1).toNat < data.size ∧
    (p + 2).toNat = p.toNat + 2 ∧
    (p + 2).toNat + 2 * (left - 1).toNat ≤ data.size := by
  have hr := cursor_rem left hl
  have hp1 : (p + 1).toNat = p.toNat + 1 := cursor_add p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
  have hp2 : (p + 2).toNat = p.toNat + 2 := cursor_add p 2 (by change p.toNat + 2 < 2 ^ 32; omega)
  rw [hp1, hp2]
  omega

def steps2Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 : UInt32) : Bool :=
  if hl : left = 0 then
    (D0 == 0 || D1 == 0) ||
      let par := scan2Reg 2 (r0.get td.val td.isLt) (r1.get td.val td.isLt) D0 D1
      par != 2 && par != (if oddAt s td.val then 1 else 0)
  else
    have hbounds := cursor_bounds data left p hsz hb hl
    let d := (data[p.toNat]'hbounds.1).toNat
    let i := data[(p + 1).toNat]'hbounds.2.1
    if hd : d < m then
      if i = 0 then
        let par := scan2Reg 0 (r0.get d hd) (r1.get d hd) D0 D1
        if par == 2 then false else
        let cv := r0.get d hd &&& D0
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D0 ^^^ cv
        steps2Cursor s data r0 r1 td hsz (left - 1) (p + 2) hbounds.2.2.2 next D1
      else if i = 1 then
        let par := scan2Reg 1 (r0.get d hd) (r1.get d hd) D0 D1
        if par == 2 then false else
        let cv := r1.get d hd &&& D1
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D1 ^^^ cv
        steps2Cursor s data r0 r1 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 next
      else false
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

def steps3Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 : UInt32) : Bool :=
  if hl : left = 0 then
    (D0 == 0 || D1 == 0 || D2 == 0) ||
      let par := scan3Reg 3 (r0.get td.val td.isLt) (r1.get td.val td.isLt) (r2.get td.val td.isLt) D0 D1 D2
      par != 2 && par != (if oddAt s td.val then 1 else 0)
  else
    have hbounds := cursor_bounds data left p hsz hb hl
    let d := (data[p.toNat]'hbounds.1).toNat
    let i := data[(p + 1).toNat]'hbounds.2.1
    if hd : d < m then
      if i = 0 then
        let par := scan3Reg 0 (r0.get d hd) (r1.get d hd) (r2.get d hd) D0 D1 D2
        if par == 2 then false else
        let cv := r0.get d hd &&& D0
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D0 ^^^ cv
        steps3Cursor s data r0 r1 r2 td hsz (left - 1) (p + 2) hbounds.2.2.2 next D1 D2
      else if i = 1 then
        let par := scan3Reg 1 (r0.get d hd) (r1.get d hd) (r2.get d hd) D0 D1 D2
        if par == 2 then false else
        let cv := r1.get d hd &&& D1
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D1 ^^^ cv
        steps3Cursor s data r0 r1 r2 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 next D2
      else if i = 2 then
        let par := scan3Reg 2 (r0.get d hd) (r1.get d hd) (r2.get d hd) D0 D1 D2
        if par == 2 then false else
        let cv := r2.get d hd &&& D2
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D2 ^^^ cv
        steps3Cursor s data r0 r1 r2 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 next
      else false
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

def steps4Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 D3 : UInt32) : Bool :=
  if hl : left = 0 then
    (D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0) ||
      let par := scan4Reg 4 (r0.get td.val td.isLt) (r1.get td.val td.isLt) (r2.get td.val td.isLt) (r3.get td.val td.isLt) D0 D1 D2 D3
      par != 2 && par != (if oddAt s td.val then 1 else 0)
  else
    have hbounds := cursor_bounds data left p hsz hb hl
    let d := (data[p.toNat]'hbounds.1).toNat
    let i := data[(p + 1).toNat]'hbounds.2.1
    if hd : d < m then
      if i = 0 then
        let par := scan4Reg 0 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) D0 D1 D2 D3
        if par == 2 then false else
        let cv := r0.get d hd &&& D0
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D0 ^^^ cv
        steps4Cursor s data r0 r1 r2 r3 td hsz (left - 1) (p + 2) hbounds.2.2.2 next D1 D2 D3
      else if i = 1 then
        let par := scan4Reg 1 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) D0 D1 D2 D3
        if par == 2 then false else
        let cv := r1.get d hd &&& D1
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D1 ^^^ cv
        steps4Cursor s data r0 r1 r2 r3 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 next D2 D3
      else if i = 2 then
        let par := scan4Reg 2 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) D0 D1 D2 D3
        if par == 2 then false else
        let cv := r2.get d hd &&& D2
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D2 ^^^ cv
        steps4Cursor s data r0 r1 r2 r3 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 next D3
      else if i = 3 then
        let par := scan4Reg 3 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) D0 D1 D2 D3
        if par == 2 then false else
        let cv := r3.get d hd &&& D3
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D3 ^^^ cv
        steps4Cursor s data r0 r1 r2 r3 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 D2 next
      else false
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

def steps5Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 D3 D4 : UInt32) : Bool :=
  if hl : left = 0 then
    (D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 || D4 == 0) ||
      let par := scan5Reg 5 (r0.get td.val td.isLt) (r1.get td.val td.isLt) (r2.get td.val td.isLt) (r3.get td.val td.isLt) (r4.get td.val td.isLt) D0 D1 D2 D3 D4
      par != 2 && par != (if oddAt s td.val then 1 else 0)
  else
    have hbounds := cursor_bounds data left p hsz hb hl
    let d := (data[p.toNat]'hbounds.1).toNat
    let i := data[(p + 1).toNat]'hbounds.2.1
    if hd : d < m then
      if i = 0 then
        let par := scan5Reg 0 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) D0 D1 D2 D3 D4
        if par == 2 then false else
        let cv := r0.get d hd &&& D0
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D0 ^^^ cv
        steps5Cursor s data r0 r1 r2 r3 r4 td hsz (left - 1) (p + 2) hbounds.2.2.2 next D1 D2 D3 D4
      else if i = 1 then
        let par := scan5Reg 1 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) D0 D1 D2 D3 D4
        if par == 2 then false else
        let cv := r1.get d hd &&& D1
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D1 ^^^ cv
        steps5Cursor s data r0 r1 r2 r3 r4 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 next D2 D3 D4
      else if i = 2 then
        let par := scan5Reg 2 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) D0 D1 D2 D3 D4
        if par == 2 then false else
        let cv := r2.get d hd &&& D2
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D2 ^^^ cv
        steps5Cursor s data r0 r1 r2 r3 r4 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 next D3 D4
      else if i = 3 then
        let par := scan5Reg 3 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) D0 D1 D2 D3 D4
        if par == 2 then false else
        let cv := r3.get d hd &&& D3
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D3 ^^^ cv
        steps5Cursor s data r0 r1 r2 r3 r4 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 D2 next D4
      else if i = 4 then
        let par := scan5Reg 4 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) D0 D1 D2 D3 D4
        if par == 2 then false else
        let cv := r4.get d hd &&& D4
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D4 ^^^ cv
        steps5Cursor s data r0 r1 r2 r3 r4 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 D2 D3 next
      else false
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

theorem cursor_nat (x : Nat) (h : x < 2 ^ 32) : x.toUInt32.toNat = x := by
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

@[inline] def steps2CursorFast {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 : UInt32) : Bool :=
  if width = 1 then
    if hsz : data.size < 2 ^ 31 then
      if hb : p + 2 * left ≤ data.size then
        have hp : p.toUInt32.toNat = p := cursor_nat p (by omega)
        have hl : left.toUInt32.toNat = left := cursor_nat left (by omega)
        steps2Cursor s data r0 r1 td hsz left.toUInt32 p.toUInt32 (by rwa [hp, hl]) D0 D1
      else steps2Reg s data width r0 r1 td left p D0 D1
    else steps2Reg s data width r0 r1 td left p D0 D1
  else steps2Reg s data width r0 r1 td left p D0 D1

@[inline] def slack2Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) : Bool :=
  if 2 ≤ m then
    if htd : td < m then
      let d1 := Native.idAt data width idsBase 1
      if h1 : d1 < m then
        let d0 := Native.idAt data width idsBase 0
        if h0 : d0 < m then
          let r0 := P.maskRow.get d0 h0
          let r1 := P.maskRow.get d1 h1
          steps2CursorFast s data width r0 r1 ⟨td, htd⟩ stepCount stepsBase (s.loc.get d0 h0) (s.loc.get d1 h1)
        else false
      else false
    else false
  else false

@[inline] def steps3CursorFast {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 : UInt32) : Bool :=
  if width = 1 then
    if hsz : data.size < 2 ^ 31 then
      if hb : p + 2 * left ≤ data.size then
        have hp : p.toUInt32.toNat = p := cursor_nat p (by omega)
        have hl : left.toUInt32.toNat = left := cursor_nat left (by omega)
        steps3Cursor s data r0 r1 r2 td hsz left.toUInt32 p.toUInt32 (by rwa [hp, hl]) D0 D1 D2
      else steps3Reg s data width r0 r1 r2 td left p D0 D1 D2
    else steps3Reg s data width r0 r1 r2 td left p D0 D1 D2
  else steps3Reg s data width r0 r1 r2 td left p D0 D1 D2

@[inline] def slack3Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) : Bool :=
  if 3 ≤ m then
    if htd : td < m then
      let d2 := Native.idAt data width idsBase 2
      if h2 : d2 < m then
        let d1 := Native.idAt data width idsBase 1
        if h1 : d1 < m then
          let d0 := Native.idAt data width idsBase 0
          if h0 : d0 < m then
            let r0 := P.maskRow.get d0 h0
            let r1 := P.maskRow.get d1 h1
            let r2 := P.maskRow.get d2 h2
            steps3CursorFast s data width r0 r1 r2 ⟨td, htd⟩ stepCount stepsBase (s.loc.get d0 h0) (s.loc.get d1 h1) (s.loc.get d2 h2)
          else false
        else false
      else false
    else false
  else false

@[inline] def steps4CursorFast {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 D3 : UInt32) : Bool :=
  if width = 1 then
    if hsz : data.size < 2 ^ 31 then
      if hb : p + 2 * left ≤ data.size then
        have hp : p.toUInt32.toNat = p := cursor_nat p (by omega)
        have hl : left.toUInt32.toNat = left := cursor_nat left (by omega)
        steps4Cursor s data r0 r1 r2 r3 td hsz left.toUInt32 p.toUInt32 (by rwa [hp, hl]) D0 D1 D2 D3
      else steps4Reg s data width r0 r1 r2 r3 td left p D0 D1 D2 D3
    else steps4Reg s data width r0 r1 r2 r3 td left p D0 D1 D2 D3
  else steps4Reg s data width r0 r1 r2 r3 td left p D0 D1 D2 D3

@[inline] def slack4Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) : Bool :=
  if 4 ≤ m then
    if htd : td < m then
      let d3 := Native.idAt data width idsBase 3
      if h3 : d3 < m then
        let d2 := Native.idAt data width idsBase 2
        if h2 : d2 < m then
          let d1 := Native.idAt data width idsBase 1
          if h1 : d1 < m then
            let d0 := Native.idAt data width idsBase 0
            if h0 : d0 < m then
              let r0 := P.maskRow.get d0 h0
              let r1 := P.maskRow.get d1 h1
              let r2 := P.maskRow.get d2 h2
              let r3 := P.maskRow.get d3 h3
              steps4CursorFast s data width r0 r1 r2 r3 ⟨td, htd⟩ stepCount stepsBase (s.loc.get d0 h0) (s.loc.get d1 h1) (s.loc.get d2 h2) (s.loc.get d3 h3)
            else false
          else false
        else false
      else false
    else false
  else false

@[inline] def steps5CursorFast {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 D3 D4 : UInt32) : Bool :=
  if width = 1 then
    if hsz : data.size < 2 ^ 31 then
      if hb : p + 2 * left ≤ data.size then
        have hp : p.toUInt32.toNat = p := cursor_nat p (by omega)
        have hl : left.toUInt32.toNat = left := cursor_nat left (by omega)
        steps5Cursor s data r0 r1 r2 r3 r4 td hsz left.toUInt32 p.toUInt32 (by rwa [hp, hl]) D0 D1 D2 D3 D4
      else steps5Reg s data width r0 r1 r2 r3 r4 td left p D0 D1 D2 D3 D4
    else steps5Reg s data width r0 r1 r2 r3 r4 td left p D0 D1 D2 D3 D4
  else steps5Reg s data width r0 r1 r2 r3 r4 td left p D0 D1 D2 D3 D4

@[inline] def slack5Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) : Bool :=
  if 5 ≤ m then
    if htd : td < m then
      let d4 := Native.idAt data width idsBase 4
      if h4 : d4 < m then
        let d3 := Native.idAt data width idsBase 3
        if h3 : d3 < m then
          let d2 := Native.idAt data width idsBase 2
          if h2 : d2 < m then
            let d1 := Native.idAt data width idsBase 1
            if h1 : d1 < m then
              let d0 := Native.idAt data width idsBase 0
              if h0 : d0 < m then
                let r0 := P.maskRow.get d0 h0
                let r1 := P.maskRow.get d1 h1
                let r2 := P.maskRow.get d2 h2
                let r3 := P.maskRow.get d3 h3
                let r4 := P.maskRow.get d4 h4
                steps5CursorFast s data width r0 r1 r2 r3 r4 ⟨td, htd⟩ stepCount stepsBase (s.loc.get d0 h0) (s.loc.get d1 h1) (s.loc.get d2 h2) (s.loc.get d3 h3) (s.loc.get d4 h4)
              else false
            else false
          else false
        else false
      else false
    else false
  else false

@[inline] def slackCursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase count stepsBase stepCount td : Nat) : Bool :=
  match count with
  | 2 => slack2Cursor P s data width idsBase stepsBase stepCount td
  | 3 => slack3Cursor P s data width idsBase stepsBase stepCount td
  | 4 => slack4Cursor P s data width idsBase stepsBase stepCount td
  | 5 => slack5Cursor P s data width idsBase stepsBase stepCount td
  | _ => slackFast P s data width idsBase count stepsBase stepCount td

end CDCert.V3.Fast32
