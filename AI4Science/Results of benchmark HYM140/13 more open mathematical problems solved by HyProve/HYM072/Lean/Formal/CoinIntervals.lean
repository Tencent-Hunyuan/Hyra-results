import Formal.Verifier
import Formal.BinaryFormula
namespace HYM072.CoinTable
def start {D : ℕ} (T : CoinTable D) (a b : Fin 4) : ℕ :=
  ∑ i : Fin b.val, T.count a (Fin.castLE b.isLt.le i)

def intervalTest {R : ℕ} (T : CoinTable (2^R)) (k : Fin 4 × Fin 4) (p : Fin 4 × Fin (2^R)) : Prop :=
  p.1=k.1 ∧ T.start k.1 k.2≤p.2.val ∧ p.2.val<T.start k.1 k.2+T.count k.1 k.2

def translatedCoin {R : ℕ} (T : CoinTable (2^R)) (a b : Fin 4) (z : Fin (2^R)) : BitVec R :=
  if a=b then (~~~(BitVec.ofFin z))+BitVec.ofNat R (2*T.start a b+T.count a b)
  else (BitVec.ofFin z)+BitVec.ofNat R (2^R+T.start b a-T.start a b)
end HYM072.CoinTable
