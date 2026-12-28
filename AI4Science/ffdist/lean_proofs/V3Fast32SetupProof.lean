import V3Fast32Setup
import V3NativeSetupProof
import TwoLevel.FastP6State

namespace CDCert.V3.Fast32
open CDCert.Fast

 theorem mkChecked_sound (M : Mx) (N : Native.Pre)
    (P : {P : Pre M.m M.n // TablesOK M N P})
    (_h : mkChecked M N = some P) : TablesOK M N P.val := P.property

 theorem mask_exact (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (h : TablesOK M N P) (e d : Fin M.m) :
    (mask P e d).toNat = Native.maskAt N e.val d.val := h.1 e d

 theorem touch_exact (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (h : TablesOK M N P) (d : Fin M.m) :
    (P.touchArr.get d.val d.isLt).toList.map Fin.val = (N.touch.getD d.val #[]).toList :=
  h.2.1 d

 theorem csr_exact (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (h : TablesOK M N P) (c : Fin M.n) :
    let info := P.colInfo.get c.val c.isLt
    csrEntries P info.start info.stop (P.hcolStop c) =
      (N.colBits.getD c.val []).map (fun bit => (bit.1, 1 <<< bit.2)) := h.2.2.1 c

 theorem synd_exact (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (h : TablesOK M N P) (c : Fin M.n) (d : Nat) (hd : d < 192) :
    let info := P.colInfo.get c.val c.isLt
    syndBit info.s0 info.s1 info.s2 d.toUInt32 = decide (d ∈ M.supp.getD c.val []) :=
  h.2.2.2.1 c d hd

 theorem lab_exact (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (h : TablesOK M N P) (c : Fin M.n) :
    (P.colInfo.get c.val c.isLt).lab.toNat = M.lab.getD c.val 0 := h.2.2.2.2 c

#print axioms mkChecked_sound
end CDCert.V3.Fast32
