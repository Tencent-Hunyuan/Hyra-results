import Formal.SelectedGraphMaps
import Formal.TableArithmetic
import Formal.ContainmentCertificate

namespace HYM072.PolynomialMaps
open Encoding PortableFormula Polynomial
variable {A : Format}

theorem active_graph_writer (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    {z : A.Val→GraphWire} (Z : Maps A graphFormat z)
    (K : ℕ) (hk : 0<K) (bound : ∀ b,∑ a,|H a b|≤K)
    (pos : ∀ x,0<edgeCard (z x))
    (ab : ∀ x,(z x).2.2.1.value<(z x).2.2.2.value)
    (lo : ∀ x,-(2*((graphField.write (z x)).length:ℚ)*K)≤(z x).2.2.1.value)
    (hi : ∀ x,(z x).2.2.2.value≤2*((graphField.write (z x)).length:ℚ)*K) :
    Maps A verifierFormat (fun x => graphCode (approximatingValues q) (graphField.write (z x)).length K (z x)) := by
  sorry

end HYM072.PolynomialMaps
