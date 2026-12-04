import Formal.SelectedGraphMaps
import Formal.TableArithmetic
import Formal.ContainmentCertificate
namespace HYM072.PolynomialMaps
def restricted (A : Format) (P : A.Val→Prop) : Format := ⟨Subtype P,fun x => A.bits x.val⟩
def legalGraphFormat := restricted graphFormat legalGraph
end HYM072.PolynomialMaps
