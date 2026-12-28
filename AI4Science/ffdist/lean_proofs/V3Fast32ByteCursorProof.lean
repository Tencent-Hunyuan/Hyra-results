import V3Fast32ByteCursor
import Mathlib.Tactic

namespace CDCert.V3.Fast32.ByteCursor

theorem get_bounded (data : ByteArray) (p : Nat) (hp : p < data.size) :
    data[p] = data.get! p := by
  simp [ByteArray.get!, hp]
  rfl

theorem read16_eq (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hp : p.toNat + 2 ≤ data.size) :
    (read16 data p hsz hp).toNat = Native.readU16 data p.toNat := by
  have he : (p + 1).toNat = p.toNat + 1 :=
    add_exact p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
  have hlo := (data[p.toNat]'(read16_bound data p hsz hp).1).toNat_lt
  have hhi := (data[(p + 1).toNat]'(read16_bound data p hsz hp).2).toNat_lt
  change (data[p.toNat]).toNat < 256 at hlo
  change (data[(p + 1).toNat]).toNat < 256 at hhi
  simp only [get_bounded] at hlo hhi
  simp only [read16, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
    get_bounded]
  change ((data.get! p.toNat).toNat +
    (256 * (data.get! (p + 1).toNat).toNat) % 4294967296) % 4294967296 = _
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), he]
  rfl

end CDCert.V3.Fast32.ByteCursor
