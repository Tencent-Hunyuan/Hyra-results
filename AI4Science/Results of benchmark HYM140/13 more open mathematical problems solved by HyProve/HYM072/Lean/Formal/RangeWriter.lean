import Formal.ScalarMaps
namespace HYM072.PolynomialMaps
def ranges (w : ℕ→Bits) (n : ℕ) := (List.range n).flatMap w
def rangeState (A : Format) := A.pair (natural.pair (raw.pair raw))
def advanceRange (A : Format) (row : (A.pair natural).Val→Bits) (s : (rangeState A).Val) :
    (rangeState A).Val := (s.1,s.2.1+1,s.2.2.2,s.2.2.2++row (s.1,s.2.1))
def rangeAt (A : Format) (row : (A.pair natural).Val→Bits) (x : A.Val) (i : ℕ) : (rangeState A).Val :=
  (x,i,ranges (fun j => row (x,j)) (i-1),ranges (fun j => row (x,j)) i)
end HYM072.PolynomialMaps
