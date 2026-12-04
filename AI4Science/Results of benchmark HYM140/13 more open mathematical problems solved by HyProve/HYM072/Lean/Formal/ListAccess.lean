import Formal.SequenceMaps
namespace HYM072.PolynomialMaps
abbrev indexed (A : Format) := (sequence A).pair natural
abbrev dropState (A : Format) := (indexed A).pair ((sequence A).pair (sequence A))
def dropAt (A : Format) (x : (indexed A).Val) (j : ℕ) : (dropState A).Val :=
  (x,x.1.drop (j-1),x.1.drop j)
end HYM072.PolynomialMaps
