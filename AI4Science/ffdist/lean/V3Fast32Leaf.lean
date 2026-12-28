import V3NativePack
import V3Fast32PackUnroll
import V3Fast32SlackSix
import V3Fast32SeparatorSix

namespace CDCert.V3.Fast32
open CDCert.Fast CDCert.TwoLevel.Exec

@[inline] def zeroSynd {m : Nat} (s : State m) : Bool := (s.s0 ||| s.s1 ||| s.s2) == 0

@[inline] def finishLeaf {m : Nat} (test : Bool) (pos : Nat) (s : State m) : State m :=
  if test then setPos pos.toUInt32 s else fail s

/-- Fixed-format UInt32 leaves. M fails so the guarded entry can retry the
 original task with the exact Nat engine. -/
def leaf {m n : Nat} (P : Pre m n) (W : Nat) (G : Array (Array Nat)) (out : List (List Nat))
    (data : ByteArray) (w : Nat) (s : State m) : State m :=
  if !s.ok then s else
  if s.pos.toNat < data.size then
    let tag := (data.get! s.pos.toNat).toNat
    let p := s.pos.toNat + 1
    let width := Native.idWidth m
    if tag = 90 then -- Z
      finishLeaf (zeroSynd s && s.logm == 0) p s
    else if tag = 87 then -- W
      finishLeaf (!zeroSynd s && decide (W ≤ w)) p s
    else if tag = 69 then -- E
      if p + 2 ≤ data.size then
        let g := Native.readU16 data p
        finishLeaf (zeroSynd s && s.logm != 0 && decide (g < G.size) &&
          out.contains (imageSorted (G.getD g #[]) (TwoLevel.ExecP6.chosenToList s.chosenBuf w []))) (p + 2) s
      else fail s
    else if tag = 75 then -- K
      if p + width ≤ data.size then
        let d := Native.readId data width p
        if hd : d < m then
          finishLeaf (oddAt s d && s.loc.get d hd == 0) (p + width) s
        else fail s
      else fail s
    else if tag = 80 then -- P
      if p < data.size then
        let count := (data.get! p).toNat
        let base := p + 1
        let stop := base + count * width
        if stop ≤ data.size then
          finishLeaf (decide (W - w < count) &&
            packFast P s data width base count) stop s
        else fail s
      else fail s
    else if tag = 76 then -- L: exact packing plus one checked XOR row
      if p < data.size then
        let count := (data.get! p).toNat
        let base := p + 1
        let afterPack := base + count * width
        if afterPack + 2 ≤ data.size then
          let separatorCount := Native.readU16 data afterPack
          let separatorBase := afterPack + 2
          let stop := separatorBase + separatorCount * width
          if stop ≤ data.size then
            finishLeaf (decide (count = W - w) && decide (0 < count) &&
              packFast P s data width base count &&
              separatorSix P s data width base separatorBase separatorCount count) stop s
          else fail s
        else fail s
      else fail s
    else if tag = 83 then -- S: checked domain-filtering derivation
      if p < data.size then
        let count := (data.get! p).toNat
        let base := p + 1
        let afterPack := base + count * width
        if afterPack + 2 ≤ data.size then
          let stepCount := Native.readU16 data afterPack
          let stepsBase := afterPack + 2
          let terminalBase := stepsBase + stepCount * (width + 1)
          if terminalBase + width ≤ data.size then
            let td := Native.readId data width terminalBase
            finishLeaf (decide (count = W - w) && decide (0 < count) &&
              packFast P s data width base count &&
              slackCursorSix P s data width base count stepsBase stepCount td) (terminalBase + width) s
          else fail s
        else fail s
      else fail s
    else fail s
  else fail s

end CDCert.V3.Fast32
