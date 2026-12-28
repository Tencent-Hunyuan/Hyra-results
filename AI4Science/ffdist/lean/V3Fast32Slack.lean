/- Fixed-byte S0 replay over UInt32 domains. Syntax bounds belong to the leaf. -/
import V3Fast32Kernel

namespace CDCert.V3.Fast32

/-- Source-domain-oriented scan using the sole canonical mask table. -/
def scan {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (cnt : Nat) (hcnt : cnt ≤ m) (skip j : Nat) (par : UInt8) : UInt8 :=
  if hj : j < cnt then
    if j == skip then scan P ds D d cnt hcnt skip (j + 1) par else
    let Dj := D.get j (Nat.lt_of_lt_of_le hj hcnt)
    let e := ds.get j (Nat.lt_of_lt_of_le hj hcnt)
    let x := mask P e d &&& Dj
    if x == 0 then scan P ds D d cnt hcnt skip (j + 1) par
    else if x == Dj then scan P ds D d cnt hcnt skip (j + 1) (par ^^^ 1)
    else 2
  else par
termination_by cnt - j

@[inline] def terminal {m n : Nat} (P : Pre m n) (s : State m)
    (cnt : Nat) (hcnt : cnt ≤ m) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (td : Fin m) : Bool :=
  TwoLevel.ExecP6.anyDomZero D cnt hcnt 0 ||
    let par := scan P ds D td cnt hcnt cnt 0 0
    par != 2 && par != (if oddAt s td.val then 1 else 0)

def stepsBytes {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width cnt : Nat) (hcnt : cnt ≤ m) (ds : Vec (Fin m) m) (td : Fin m) :
    Nat → Nat → Vec UInt32 m → Bool
  | 0, _, D => terminal P s cnt hcnt ds D td
  | left + 1, p, D =>
    let d := Native.readId data width p
    let i := (data.get! (p + width)).toNat
    if hd : d < m then
      if hi : i < cnt then
        let par := scan P ds D ⟨d, hd⟩ cnt hcnt i 0 0
        if par == 2 then false else
        let Di := D.get i (Nat.lt_of_lt_of_le hi hcnt)
        let e := ds.get i (Nat.lt_of_lt_of_le hi hcnt)
        let cv := mask P e ⟨d, hd⟩ &&& Di
        let newD := if (if oddAt s d then (1 : UInt8) else 0) != par then cv else Di ^^^ cv
        stepsBytes P s data width cnt hcnt ds td left (p + width + 1)
          (D.set i newD (Nat.lt_of_lt_of_le hi hcnt))
      else false
    else false

/-- Reuses the state's scratch allocations. The scratch contents are not semantic
 state and do not need to be retained after a leaf has accepted. -/
def loadSlack {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount cnt : Nat) (hcnt : cnt ≤ m) (td : Fin m) :
    (left : Nat) → left ≤ cnt → Vec (Fin m) m → Vec UInt32 m → Bool
  | 0, _, ds, D => stepsBytes P s data width cnt hcnt ds td stepCount stepsBase D
  | left + 1, hleft, ds, D =>
    let e := Native.idAt data width idsBase left
    if he : e < m then
      have hi : left < m := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hleft) hcnt
      loadSlack P s data width idsBase stepsBase stepCount cnt hcnt td left
        (Nat.le_trans (Nat.le_succ _) hleft) (ds.set left ⟨e, he⟩ hi)
        (D.set left (s.loc.get e he) hi)
    else false

@[inline] def slackBytes {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase count stepsBase stepCount td : Nat) : Bool :=
  if hcnt : count ≤ m then
    if htd : td < m then
      loadSlack P s data width idsBase stepsBase stepCount count hcnt ⟨td, htd⟩
        count (Nat.le_refl _) s.dsBuf s.domBuf
    else false
  else false

end CDCert.V3.Fast32
