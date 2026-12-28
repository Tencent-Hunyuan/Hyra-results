import V3NativeBytes

namespace CDCert.V3.Fast32.ByteCursor

theorem add_exact (p inc : UInt32) (h : p.toNat + inc.toNat < 2 ^ 32) :
    (p + inc).toNat = p.toNat + inc.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

theorem read16_bound (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hp : p.toNat + 2 ≤ data.size) :
    p.toNat < data.size ∧ (p + 1).toNat < data.size := by
  have he := add_exact p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
  change (p + 1).toNat = p.toNat + 1 at he
  rw [he]
  omega

/-- Fixed-width header primitive with erased bounds; both reads compile to fget. -/
@[inline] def read16 (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hp : p.toNat + 2 ≤ data.size) : UInt32 :=
  let h := read16_bound data p hsz hp
  (data[p.toNat]'h.1).toUInt32 + 256 * (data[(p + 1).toNat]'h.2).toUInt32

end CDCert.V3.Fast32.ByteCursor
