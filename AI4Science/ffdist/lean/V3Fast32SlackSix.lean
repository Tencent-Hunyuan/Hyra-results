/- Scalar-register and UInt32-cursor S6 replay; existing S2..S5 stays unchanged. -/
import V3Fast32SlackCursor

namespace CDCert.V3.Fast32

@[inline] def scan6Reg (skip : Nat) (c0 c1 c2 c3 c4 c5 D0 D1 D2 D3 D4 D5 : UInt32) : UInt8 :=
  chkSkip skip 0 c0 D0 0 (fun par0 =>
  chkSkip skip 1 c1 D1 par0 (fun par1 =>
  chkSkip skip 2 c2 D2 par1 (fun par2 =>
  chkSkip skip 3 c3 D3 par2 (fun par3 =>
  chkSkip skip 4 c4 D4 par3 (fun par4 =>
  chkSkip skip 5 c5 D5 par4 (fun par5 =>
  par5))))))

def steps6Reg {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (td : Fin m) : Nat → Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Bool
  | 0, _, D0, D1, D2, D3, D4, D5 =>
    (D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 || D4 == 0 || D5 == 0) ||
      let par := scan6Reg 6 (r0.get td.val td.isLt) (r1.get td.val td.isLt) (r2.get td.val td.isLt) (r3.get td.val td.isLt) (r4.get td.val td.isLt) (r5.get td.val td.isLt) D0 D1 D2 D3 D4 D5
      par != 2 && par != (if oddAt s td.val then 1 else 0)
  | left + 1, p, D0, D1, D2, D3, D4, D5 =>
    let d := Native.readId data width p
    let i := (data.get! (p + width)).toNat
    if hd : d < m then
      if i = 0 then
        let par := scan6Reg 0 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r0.get d hd &&& D0
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D0 ^^^ cv
        steps6Reg s data width r0 r1 r2 r3 r4 r5 td left (p + width + 1) next D1 D2 D3 D4 D5
      else if i = 1 then
        let par := scan6Reg 1 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r1.get d hd &&& D1
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D1 ^^^ cv
        steps6Reg s data width r0 r1 r2 r3 r4 r5 td left (p + width + 1) D0 next D2 D3 D4 D5
      else if i = 2 then
        let par := scan6Reg 2 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r2.get d hd &&& D2
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D2 ^^^ cv
        steps6Reg s data width r0 r1 r2 r3 r4 r5 td left (p + width + 1) D0 D1 next D3 D4 D5
      else if i = 3 then
        let par := scan6Reg 3 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r3.get d hd &&& D3
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D3 ^^^ cv
        steps6Reg s data width r0 r1 r2 r3 r4 r5 td left (p + width + 1) D0 D1 D2 next D4 D5
      else if i = 4 then
        let par := scan6Reg 4 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r4.get d hd &&& D4
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D4 ^^^ cv
        steps6Reg s data width r0 r1 r2 r3 r4 r5 td left (p + width + 1) D0 D1 D2 D3 next D5
      else if i = 5 then
        let par := scan6Reg 5 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r5.get d hd &&& D5
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D5 ^^^ cv
        steps6Reg s data width r0 r1 r2 r3 r4 r5 td left (p + width + 1) D0 D1 D2 D3 D4 next
      else false
    else false

def steps6Cursor {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 D3 D4 D5 : UInt32) : Bool :=
  if hl : left = 0 then
    (D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 || D4 == 0 || D5 == 0) ||
      let par := scan6Reg 6 (r0.get td.val td.isLt) (r1.get td.val td.isLt) (r2.get td.val td.isLt) (r3.get td.val td.isLt) (r4.get td.val td.isLt) (r5.get td.val td.isLt) D0 D1 D2 D3 D4 D5
      par != 2 && par != (if oddAt s td.val then 1 else 0)
  else
    have hbounds := cursor_bounds data left p hsz hb hl
    let d := (data[p.toNat]'hbounds.1).toNat
    let i := data[(p + 1).toNat]'hbounds.2.1
    if hd : d < m then
      if i = 0 then
        let par := scan6Reg 0 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r0.get d hd &&& D0
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D0 ^^^ cv
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2 next D1 D2 D3 D4 D5
      else if i = 1 then
        let par := scan6Reg 1 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r1.get d hd &&& D1
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D1 ^^^ cv
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 next D2 D3 D4 D5
      else if i = 2 then
        let par := scan6Reg 2 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r2.get d hd &&& D2
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D2 ^^^ cv
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 next D3 D4 D5
      else if i = 3 then
        let par := scan6Reg 3 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r3.get d hd &&& D3
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D3 ^^^ cv
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 D2 next D4 D5
      else if i = 4 then
        let par := scan6Reg 4 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r4.get d hd &&& D4
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D4 ^^^ cv
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 D2 D3 next D5
      else if i = 5 then
        let par := scan6Reg 5 (r0.get d hd) (r1.get d hd) (r2.get d hd) (r3.get d hd) (r4.get d hd) (r5.get d hd) D0 D1 D2 D3 D4 D5
        if par == 2 then false else
        let cv := r5.get d hd &&& D5
        let next := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else D5 ^^^ cv
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2 D0 D1 D2 D3 D4 next
      else false
    else false
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left hl; omega

@[inline] def steps6CursorFast {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 D3 D4 D5 : UInt32) : Bool :=
  if width = 1 then
    if hsz : data.size < 2 ^ 31 then
      if hb : p + 2 * left ≤ data.size then
        have hp : p.toUInt32.toNat = p := cursor_nat p (by omega)
        have hl : left.toUInt32.toNat = left := cursor_nat left (by omega)
        steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz left.toUInt32 p.toUInt32 (by rwa [hp, hl]) D0 D1 D2 D3 D4 D5
      else steps6Reg s data width r0 r1 r2 r3 r4 r5 td left p D0 D1 D2 D3 D4 D5
    else steps6Reg s data width r0 r1 r2 r3 r4 r5 td left p D0 D1 D2 D3 D4 D5
  else steps6Reg s data width r0 r1 r2 r3 r4 r5 td left p D0 D1 D2 D3 D4 D5

@[inline] def slack6Reg {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) : Bool :=
  if 6 ≤ m then
    if htd : td < m then
      let d5 := Native.idAt data width idsBase 5
      if h5 : d5 < m then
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
                  let r5 := P.maskRow.get d5 h5
                  steps6Reg s data width r0 r1 r2 r3 r4 r5 ⟨td, htd⟩ stepCount stepsBase (s.loc.get d0 h0) (s.loc.get d1 h1) (s.loc.get d2 h2) (s.loc.get d3 h3) (s.loc.get d4 h4) (s.loc.get d5 h5)
                else false
              else false
            else false
          else false
        else false
      else false
    else false
  else false

@[inline] def slack6Cursor {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) : Bool :=
  if 6 ≤ m then
    if htd : td < m then
      let d5 := Native.idAt data width idsBase 5
      if h5 : d5 < m then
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
                  let r5 := P.maskRow.get d5 h5
                  steps6CursorFast s data width r0 r1 r2 r3 r4 r5 ⟨td, htd⟩ stepCount stepsBase (s.loc.get d0 h0) (s.loc.get d1 h1) (s.loc.get d2 h2) (s.loc.get d3 h3) (s.loc.get d4 h4) (s.loc.get d5 h5)
                else false
              else false
            else false
          else false
        else false
      else false
    else false
  else false

@[inline] def slackCursorSix {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase count stepsBase stepCount td : Nat) : Bool :=
  if count = 6 then slack6Cursor P s data width idsBase stepsBase stepCount td
  else slackCursor P s data width idsBase count stepsBase stepCount td

end CDCert.V3.Fast32
