import Formal.AffineResources
import Formal.ThresholdEncoding
namespace HYM072
open Polynomial
structure RationalAffine where
  scale : ℚ
  offset : ℚ
  error : ℚ

def RationalAffine.real (f : RationalAffine) : AffineEstimate := ⟨f.scale,f.offset,f.error⟩
def RationalAffine.thenStep (f g : RationalAffine) : RationalAffine :=
  ⟨g.scale*f.scale,g.offset+g.scale*f.offset,g.error+g.scale*f.error⟩
def RationalAffine.compose (fs : List RationalAffine) := fs.foldl thenStep ⟨1,0,0⟩
def RationalAffine.parameters (f : RationalAffine) := [f.scale,f.offset,f.error]
noncomputable def realMajorant (p : Polynomial ℝ) : Polynomial ℕ :=
  1+p.sum (fun i c => monomial i ⌈|c|⌉₊)
end HYM072
