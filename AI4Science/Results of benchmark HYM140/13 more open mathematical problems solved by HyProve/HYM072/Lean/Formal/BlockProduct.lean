import Formal.IsingBlock
import Mathlib.Algebra.BigOperators.Pi

namespace HYM072
namespace IsingBlock
open Matrix

def productMatrix [Fintype I] (A : I → Matrix U V ℂ) : Matrix (I → U) (I → V) ℂ :=
  fun x y => ∏ i,A i (x i) (y i)

def atSite [Fintype I] [DecidableEq I] [DecidableEq U] (k : I) (A : Matrix U U ℂ) :=
  productMatrix (fun j => if j=k then A else 1)

noncomputable def allCode (I : Type) [Fintype I] := productMatrix (fun _ : I => code)

def totalPin (I : Type) [Fintype I] [DecidableEq I] := ∑ k : I,atSite k pin
def totalField [Fintype I] [DecidableEq I] (μ : I → ℂ) := ∑ k,μ k • atSite k field

end IsingBlock
end HYM072
