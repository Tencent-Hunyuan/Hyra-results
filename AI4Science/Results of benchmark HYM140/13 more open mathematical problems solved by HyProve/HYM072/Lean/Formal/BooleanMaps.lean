import Formal.ScalarMaps
namespace HYM072.PolynomialMaps
def filterBits : BitStreams.Trans (Option Bool) where
  next s b := some (s.getD b)
  left s b := if s=some true then oneOut b else noneOut
  right _ _ := noneOut
def tailBits : BitStreams.Trans Bool where
  next _ _ := true
  left s b := if s then oneOut b else noneOut
  right _ _ := noneOut
end HYM072.PolynomialMaps
