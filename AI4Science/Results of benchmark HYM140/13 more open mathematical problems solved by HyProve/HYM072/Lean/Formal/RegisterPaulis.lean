import Formal.Padding
namespace HYM072
noncomputable def splitMatrix (n m : ℕ) (A : QMatrix (n+m)) :=
  Matrix.reindex (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm A
end HYM072
