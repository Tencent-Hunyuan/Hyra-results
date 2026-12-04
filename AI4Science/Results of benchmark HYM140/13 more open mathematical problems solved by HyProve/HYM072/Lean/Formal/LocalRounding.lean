import Formal.LocalAcceptance
import Formal.Scale
namespace HYM072
open Matrix
def nearestNumerator (k : ℕ) (x : ℚ) : ℤ := ⌊(2:ℚ)^k*x+1/2⌋
def valueDyadic (k : ℕ) (z : ℤ) : ℚ := (z:ℚ)/2^k

def approximateNumerator (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (u : ℕ) (a b : Fin 4) : ℤ :=
  let z := nearestNumerator u (approx (u+2) (min a b) (max a b))
  if a=b then z else min z 0

def selectLocal (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun a b => (if a=b then 1/2+valueDyadic v t/(2:ℚ)^r else 0) - M*valueDyadic u (H a b)/(2:ℚ)^r

def idleLocal : Matrix (Fin 4) (Fin 4) ℚ := fun a b => if a=b then 1/2 else 0
def coinPrecision (r u v : ℕ) := 2+r+max u v

def selectNumerator (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin 4) : ℤ :=
  let L := max u v
  (if a=b then 2^(1+r+L)+4*t*2^(L-v) else 0)-4*M*(H a b)*2^(L-u)
end HYM072
