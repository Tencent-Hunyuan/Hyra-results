import V3Fast32PackUnroll
import V3Fast32KernelProof

namespace CDCert.V3.Fast32

theorem pack2_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : pack2 P s data width base = packBytes P s data width base 2 := by
  unfold pack2
  dsimp only
  split_ifs <;> simp_all [packBytes, pairBytes, mask, Bool.and_assoc]

theorem pack3_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : pack3 P s data width base = packBytes P s data width base 3 := by
  unfold pack3
  dsimp only
  split_ifs <;> simp_all [packBytes, pairBytes, mask, Bool.and_assoc]

theorem pack4_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : pack4 P s data width base = packBytes P s data width base 4 := by
  unfold pack4
  dsimp only
  split_ifs <;> simp_all [packBytes, pairBytes, mask, Bool.and_assoc]

set_option maxHeartbeats 2000000 in
theorem pack5_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : pack5 P s data width base = packBytes P s data width base 5 := by
  unfold pack5
  dsimp only
  split_ifs <;> simp_all [packBytes, pairBytes, mask, Bool.and_assoc]

theorem packFast_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base count : Nat) :
    packFast P s data width base count = packBytes P s data width base count := by
  unfold packFast
  split <;> simp_all only [pack2_eq, pack3_eq, pack4_eq, pack5_eq]

#print axioms packFast_eq
end CDCert.V3.Fast32
