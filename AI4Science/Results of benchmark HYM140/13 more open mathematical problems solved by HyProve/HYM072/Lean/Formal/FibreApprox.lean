import Formal.Chain

namespace HYM072

def horner (s : ℝ) : List ℚ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + s * horner s cs

/-- The three excited coordinates divided by s. The fourth-order terms are
    included so applying the O(1/s) diagonal fields leaves an O(s⁴) residual. -/
def tailCoeffs : Bool → Bool → Fin 4 → List ℚ
  | false, false => ![[], [0, 0, 0, 0], [1/2, -19/8, 357/32, -6631/128], [0, 0, 0, 0]]
  | false, true => ![[], [0, 0, 0, 0], [1, 3/2, 5/4, -9/8], [0, 0, 0, 0]]
  | true, false => ![[], [1/2, 1, 7/4, 107/32], [1/2, -19/8, 355/32, -6623/128], [0, 1/8, -37/32, 1017/128]]
  | true, true => ![[], [1/2, 1, 25/16, 119/128], [1, 3/2, 19/16, -261/128], [0, 3/8, 7/64, 155/512]]

/-- Residual polynomial divided by s⁴. The matrix identity using this table
    is checked in Lean by exact rational polynomial arithmetic. -/
def residualCoeffs : Bool → Bool → Fin 4 → List ℚ
  | false, false => ![[6631/128, 0, 0, 0], [0, 0, 0, 0], [-121689/256, -20197/256, 126719/512, -2367267/4096], [0, 0, 0, 0]]
  | false, true => ![[9/4, 0, 0, 0], [0, 0, 0, 0], [103/8, 21/4, -1/4, -45/16], [0, 0, 0, 0]]
  | true, false => ![[6195/128, 0, 0, 0], [-421/64, 441/32, 4577/256, 43977/1024], [-122551/256, -195/2, 109379/512, -2722053/4096], [24759/128, 713/64, -13197/512, 417987/4096]]
  | true, true => ![[403/128, 0, 0, 0], [2997/512, 3203/256, 2527/256, 7497/2048], [9585/512, 1423/256, -891/256, -16443/2048], [4657/1024, 2735/1024, 1681/1024, 9765/8192]]

noncomputable def trial (s : ℝ) (p r : Bool) (i : Fin 4) : ℝ :=
  if i=0 then 1 else s*horner s (tailCoeffs p r i)

end HYM072
