import V3Fast32Kernel
import V3NativePackProof

namespace CDCert.V3.Fast32

 theorem u32_and_zero_nat (a b : UInt32) (h : ((a &&& b) == 0) = true) :
    ((a.toNat &&& b.toNat) == 0) = true := by
  apply beq_iff_eq.mpr
  have hh := congrArg UInt32.toNat (beq_iff_eq.mp h)
  simpa only [UInt32.toNat_and, UInt32.toNat_zero] using hh

section
variable {m n : Nat} (N : Native.Pre) (P : Pre m n) (s : State m) (r : Native.State)
variable (hmask : ∀ e d : Fin m, (mask P e d).toNat = Native.maskAt N e.val d.val)
variable (hloc : ∀ d : Fin m, (s.loc.get d.val d.isLt).toNat = r.loc.getD d.val 0)
variable (hsynd : ∀ d : Nat, d < m → oddAt s d = (r.synd.get! d == 1))

include hmask hloc in
 theorem pairBytes_sound (data : ByteArray) (width base : Nat) (d : Fin m) (count : Nat)
    (h : pairBytes P s data width base d count = true) :
    Native.pairBytes N r.loc data width base d.val count = true := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [pairBytes] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true] at h
      rw [Native.pairBytes]
      simp only [Bool.and_eq_true]
      refine ⟨⟨h.1.1, ?_⟩, ih h.2⟩
      have hz := u32_and_zero_nat _ _ h.1.2
      simpa only [hmask, hloc] using hz
    · contradiction

include hmask hloc hsynd in
 theorem packBytes_sound (hm : N.m = m) (data : ByteArray) (width base count : Nat)
    (h : packBytes P s data width base count = true) :
    Native.packBytes N r data width base count = true := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [packBytes] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at h
      simp only [Native.packBytes, Bool.and_eq_true]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ih h.2⟩
      · exact decide_eq_true (hm.symm ▸ hd)
      · exact (hsynd _ hd).symm.trans h.1.1
      · exact pairBytes_sound N P s r hmask hloc data width base ⟨_, hd⟩ count h.1.2
    · contradiction

include hmask in
 theorem xorMaskBytes_toNat (data : ByteArray) (width base count : Nat)
    (hids : ∀ j < count, Native.idAt data width base j < m) (d : Fin m) :
    (xorMaskBytes P data width base d count).toNat =
      Native.xorMaskBytes N data width base d.val count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hd := hids count (by omega)
    rw [xorMaskBytes, UInt32.toNat_xor, Native.xorMaskBytes,
      ih (fun j hj => hids j (by omega)), maskId, dif_pos hd, hmask]

include hsynd in
 theorem xorSyndBytes_eq (data : ByteArray) (width base count : Nat)
    (hids : ∀ j < count, Native.idAt data width base j < m) :
    xorSyndBytes s data width base count = Native.xorSyndBytes r data width base count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [xorSyndBytes, Native.xorSyndBytes, hsynd _ (hids count (by omega)),
      ih (fun j hj => hids j (by omega))]

include hmask hloc in
 theorem separatorBytes_sound (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat)
    (hids : ∀ j < separatorCount, Native.idAt data width separatorBase j < m)
    (h : separatorBytes P s data width packedBase separatorBase separatorCount count = true) :
    Native.separatorBytes N r data width packedBase separatorBase separatorCount count = true := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [separatorBytes] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at h
      rw [Native.separatorBytes]
      simp only [Bool.and_eq_true]
      refine ⟨?_, ih h.2⟩
      have hz := u32_and_zero_nat _ _ h.1
      simpa only [xorMaskBytes_toNat N P hmask data width separatorBase separatorCount hids,
        hloc ⟨_, hd⟩] using hz
    · contradiction
end

#print axioms packBytes_sound
#print axioms separatorBytes_sound

end CDCert.V3.Fast32
