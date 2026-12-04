import Formal.TIMGraph
import Formal.ContainmentCertificate
import Formal.AffineEncoding
namespace HYM072
open Encoding Polynomial
def unitGraphVerifier (w : Bits) := rawVerifier (fun _ => hStar) (fun _ => 1) (matrixBound (fun _ => hStar)) w
def unitGraphThresholds (N : ℕ) := lengthThresholds (fun _ => 1) (matrixBound (fun _ => hStar)) N
def VerifierCode.distinguishes (v : VerifierCode) (p : ℚ×ℚ) (yes no : Prop) : Prop :=
  (yes → ∃ x, ‖x‖=1 ∧ (p.2:ℝ)≤v.acceptance x) ∧ (no → ∀ x, ‖x‖=1 → v.acceptance x≤(p.1:ℝ))
end HYM072
