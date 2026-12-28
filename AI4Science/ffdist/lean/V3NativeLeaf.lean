import V3NativePack
import V3NativeSlack
import V3NativeDualBytes

namespace CDCert.V3.Native
open CDCert.Fast CDCert.TwoLevel.Exec

@[inline] def finishLeaf (test : Bool) (pos : Nat) (s : State) : State :=
  if test then setPos pos s else fail s

/-- Fixed-format native leaves. Every field's complete byte extent is checked
 before its value can contribute to acceptance. All counts and masks are Nat. -/
def leaf (M : Mx) (P : Pre) (W : Nat) (G : Array (Array Nat)) (out : List (List Nat))
    (data : ByteArray) (w : Nat) (s : State) : State :=
  if !s.ok then s else
  if s.pos < data.size then
    let tag := (data.get! s.pos).toNat
    let p := s.pos + 1
    let width := idWidth P.m
    if tag = 90 then -- Z
      finishLeaf (s.odd == 0 && s.logm == 0) p s
    else if tag = 87 then -- W
      finishLeaf (decide (0 < s.odd) && decide (W ≤ w)) p s
    else if tag = 69 then -- E
      if p + 2 ≤ data.size then
        let g := readU16 data p
        finishLeaf (s.odd == 0 && s.logm != 0 && decide (g < G.size) &&
          out.contains (imageSorted (G.getD g #[]) s.chosen)) (p + 2) s
      else fail s
    else if tag = 75 then -- K
      if p + width ≤ data.size then
        let d := readId data width p
        finishLeaf (decide (d < P.m) && s.synd.get! d == 1 &&
          s.loc.getD d 0 == 0) (p + width) s
      else fail s
    else if tag = 80 then -- P
      if p < data.size then
        let count := (data.get! p).toNat
        let base := p + 1
        let stop := base + count * width
        if stop ≤ data.size then
          finishLeaf (decide (W - w < count) &&
            packBytes P s data width base count) stop s
        else fail s
      else fail s
    else if tag = 76 then -- L: exact packing plus one checked XOR row
      if p < data.size then
        let count := (data.get! p).toNat
        let base := p + 1
        let afterPack := base + count * width
        if afterPack + 2 ≤ data.size then
          let separatorCount := readU16 data afterPack
          let separatorBase := afterPack + 2
          let stop := separatorBase + separatorCount * width
          if stop ≤ data.size then
            finishLeaf (decide (count = W - w) && decide (0 < count) &&
              packBytes P s data width base count &&
              idsInRange P.m data width separatorBase separatorCount &&
              xorSyndBytes s data width separatorBase separatorCount &&
              separatorBytes P s data width base separatorBase separatorCount count) stop s
          else fail s
        else fail s
      else fail s
    else if tag = 83 then -- S: checked domain-filtering derivation
      if p < data.size then
        let count := (data.get! p).toNat
        let base := p + 1
        let afterPack := base + count * width
        if afterPack + 2 ≤ data.size then
          let stepCount := readU16 data afterPack
          let stepsBase := afterPack + 2
          let terminalBase := stepsBase + stepCount * (width + 1)
          if terminalBase + width ≤ data.size then
            let td := readId data width terminalBase
            finishLeaf (decide (count = W - w) && decide (0 < count) &&
              packBytes P s data width base count &&
              slackCheck P s (readIds data width base count)
                (readSteps data width stepsBase stepCount) td) (terminalBase + width) s
          else fail s
        else fail s
      else fail s
    else if tag = 77 then -- M: general weighted derived-row certificate
      if p + 4 ≤ data.size then
        let rowCount := readU16 data p
        let capacity := readU16 data (p + 2)
        match parseDualRows data width rowCount (p + 4) with
        | none => fail s
        | some (rows, stop) => finishLeaf (dualCheck M s (W - w) capacity rows) stop s
      else fail s
    else fail s
  else fail s

end CDCert.V3.Native
