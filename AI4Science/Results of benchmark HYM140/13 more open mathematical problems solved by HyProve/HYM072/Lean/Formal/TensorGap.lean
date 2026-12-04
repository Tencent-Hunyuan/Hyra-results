import Formal.FibreOrder
namespace HYM072
def vectorTensor {I J : Type*} (v : I → ℂ) (w : J → ℂ) (q : I × J) : ℂ := v q.1*w q.2
end HYM072
