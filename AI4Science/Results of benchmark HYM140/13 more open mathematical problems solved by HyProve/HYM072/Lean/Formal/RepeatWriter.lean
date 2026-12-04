import Formal.StraightProgram
namespace HYM072.RegisterAction
open Encoding BitArithmetic

def copiesOf (d : Bits) (k : ℕ) : Bits := (List.replicate k d).flatten
def repeatBody [DecidableEq R] (src tmp dst : R) (ne : tmp≠dst) : List (Instruction R) :=
  [.assign tmp (.input src),.pour tmp [dst] (by simp) (by simp [ne])]

def repeatedStore [DecidableEq R] (s : Store R) (cnt src dst : R) (k : ℕ) : Store R :=
  Function.update (Function.update s cnt []) dst ((copiesOf (s src) k).reverse++s dst)
end HYM072.RegisterAction
