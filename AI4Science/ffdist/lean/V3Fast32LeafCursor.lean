import V3Fast32Leaf
import V3Fast32ByteCursor
import V3Fast32SeparatorSix
import V3Fast32PackCursor
import V3Fast32SlackSix

namespace CDCert.V3.Fast32
open CDCert.Fast CDCert.TwoLevel.Exec

theorem leaf_read16_lt (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hp : p.toNat + 2 ≤ data.size) :
    (ByteCursor.read16 data p hsz hp).toNat < 65536 := by
  have h := ByteCursor.read16_bound data p hsz hp
  have h0 := (data[p.toNat]'h.1).toNat_lt
  have h1 := (data[(p + 1).toNat]'h.2).toNat_lt
  change (data[p.toNat]).toNat < 256 at h0
  change (data[(p + 1).toNat]).toNat < 256 at h1
  simp only [ByteCursor.read16, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
  change ((data[p.toNat]).toNat + (256 * (data[(p + 1).toNat]).toNat) % 4294967296) % 4294967296 < 65536
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] def finishLeafCursor {m : Nat} (test : Bool) (pos : UInt32) (s : State m) : State m :=
  if test then setPos pos s else fail s

/-- One-byte headers use native-word arithmetic and erased byte-read bounds. -/
def leafCursorCore {m n : Nat} (P : Pre m n) (W : Nat) (G : Array (Array Nat))
    (out : List (List Nat)) (data : ByteArray) (hsz : data.size < 2 ^ 31)
    (w : Nat) (s : State m) : State m :=
  if !s.ok then s else
  if hp0 : s.pos.toNat < data.size then
    let tag := data[s.pos.toNat]'hp0
    let p := s.pos + 1
    have hp : p.toNat = s.pos.toNat + 1 :=
      ByteCursor.add_exact s.pos 1 (by change s.pos.toNat + 1 < 2 ^ 32; omega)
    have hp1 : (p + 1).toNat = p.toNat + 1 :=
      ByteCursor.add_exact p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
    have hp2 : (p + 2).toNat = p.toNat + 2 :=
      ByteCursor.add_exact p 2 (by change p.toNat + 2 < 2 ^ 32; omega)
    if tag = 90 then
      finishLeafCursor (zeroSynd s && s.logm == 0) p s
    else if tag = 87 then
      finishLeafCursor (!zeroSynd s && decide (W ≤ w)) p s
    else if tag = 69 then
      if hg : (p + 2).toNat ≤ data.size then
        let g := ByteCursor.read16 data p hsz (by omega)
        finishLeafCursor (zeroSynd s && s.logm != 0 && decide (g.toNat < G.size) &&
          out.contains (imageSorted (G.getD g.toNat #[])
            (TwoLevel.ExecP6.chosenToList s.chosenBuf w []))) (p + 2) s
      else fail s
    else if tag = 75 then
      if hk : (p + 1).toNat ≤ data.size then
        let d := (data[p.toNat]'(by omega)).toNat
        if hd : d < m then
          finishLeafCursor (oddAt s d && s.loc.get d hd == 0) (p + 1) s
        else fail s
      else fail s
    else if tag = 80 then
      if hc : p.toNat < data.size then
        let count := (data[p.toNat]'hc).toUInt32
        have hcount : count.toNat < 256 := (data[p.toNat]'hc).toNat_lt
        let base := p + 1
        let stop := base + count
        have hstop : stop.toNat = base.toNat + count.toNat :=
          ByteCursor.add_exact base count (by dsimp only [base]; omega)
        if hacc : stop.toNat ≤ data.size then
          finishLeafCursor (decide (W - w < count.toNat) &&
            packCursorBounded P s data base count.toNat hsz (by omega)) stop s
        else fail s
      else fail s
    else if tag = 76 then
      if hc : p.toNat < data.size then
        let count := (data[p.toNat]'hc).toUInt32
        have hcount : count.toNat < 256 := (data[p.toNat]'hc).toNat_lt
        let base := p + 1
        let afterPack := base + count
        have ha : afterPack.toNat = base.toNat + count.toNat :=
          ByteCursor.add_exact base count (by dsimp only [base]; omega)
        have ha2 : (afterPack + 2).toNat = afterPack.toNat + 2 :=
          ByteCursor.add_exact afterPack 2 (by change afterPack.toNat + 2 < 2 ^ 32; dsimp only [base] at ha; omega)
        if hg : (afterPack + 2).toNat ≤ data.size then
          let sepCount := ByteCursor.read16 data afterPack hsz (by omega)
          have hsep : sepCount.toNat < 65536 := leaf_read16_lt data afterPack hsz _
          let sepBase := afterPack + 2
          let stop := sepBase + sepCount
          have hstop : stop.toNat = sepBase.toNat + sepCount.toNat :=
            ByteCursor.add_exact sepBase sepCount (by dsimp only [sepBase]; omega)
          if stop.toNat ≤ data.size then
            finishLeafCursor (decide (count.toNat = W - w) && decide (0 < count.toNat) &&
              packCursorBounded P s data base count.toNat hsz (by omega) &&
              separatorSix P s data 1 base.toNat sepBase.toNat sepCount.toNat count.toNat) stop s
          else fail s
        else fail s
      else fail s
    else if tag = 83 then
      if hc : p.toNat < data.size then
        let count := (data[p.toNat]'hc).toUInt32
        have hcount : count.toNat < 256 := (data[p.toNat]'hc).toNat_lt
        let base := p + 1
        let afterPack := base + count
        have ha : afterPack.toNat = base.toNat + count.toNat :=
          ByteCursor.add_exact base count (by dsimp only [base]; omega)
        have ha2 : (afterPack + 2).toNat = afterPack.toNat + 2 :=
          ByteCursor.add_exact afterPack 2 (by change afterPack.toNat + 2 < 2 ^ 32; dsimp only [base] at ha; omega)
        if hg : (afterPack + 2).toNat ≤ data.size then
          let stepCount := ByteCursor.read16 data afterPack hsz (by omega)
          have hstep : stepCount.toNat < 65536 := leaf_read16_lt data afterPack hsz _
          let stepsBase := afterPack + 2
          have hmul : (stepCount * 2).toNat = stepCount.toNat * 2 := by
            rw [UInt32.toNat_mul, Nat.mod_eq_of_lt (by change stepCount.toNat * 2 < 2 ^ 32; omega)]
            rfl
          let terminalBase := stepsBase + stepCount * 2
          have ht : terminalBase.toNat = stepsBase.toNat + stepCount.toNat * 2 := by
            rw [show terminalBase = stepsBase + stepCount * 2 from rfl,
              ByteCursor.add_exact stepsBase (stepCount * 2) (by dsimp only [stepsBase]; omega), hmul]
          have ht1 : (terminalBase + 1).toNat = terminalBase.toNat + 1 :=
            ByteCursor.add_exact terminalBase 1 (by change terminalBase.toNat + 1 < 2 ^ 32; dsimp only [stepsBase] at ht; omega)
          if htd : (terminalBase + 1).toNat ≤ data.size then
            let td := (data[terminalBase.toNat]'(by omega)).toNat
            finishLeafCursor (decide (count.toNat = W - w) && decide (0 < count.toNat) &&
              packCursorBounded P s data base count.toNat hsz (by omega) &&
              slackCursorSix P s data 1 base.toNat count.toNat stepsBase.toNat stepCount.toNat td)
              (terminalBase + 1) s
          else fail s
        else fail s
      else fail s
    else fail s
  else fail s

@[inline] def leafCursor {m n : Nat} (P : Pre m n) (W : Nat) (G : Array (Array Nat))
    (out : List (List Nat)) (data : ByteArray) (w : Nat) (s : State m) : State m :=
  if h : data.size < 2 ^ 31 ∧ m ≤ 192 then
    leafCursorCore P W G out data h.1 w s
  else leaf P W G out data w s

end CDCert.V3.Fast32
