# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-14bdbfa6521942cb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement against the trusted F009/F002/F014 premises and audited the proof in order. The large-time strategy is coherent, but Step 4 contains a false tangential distributional derivative sign and applies the codimension-one construction outside the bounded-graph hypotheses under which that construction was stated and proved. Therefore the proof as written is not certifiable.",
      "critical_errors": [
        {
          "location": "Step 4, paragraph beginning 'Because η∈C¹' and the justification of (5)",
          "issue": "For u_0^η=1_{x_N≤η(x')}, distributional differentiation gives ⟨∂_i u_0^η,φ⟩=∫_{R^{N-1}} φ(y',η(y')) ∂_iη(y') dy'. Hence ∂_i u_0^η=μ_{η,∂_iη}, not μ_{η,-∂_iη}. Consequently the claimed identity Y_i=Z_{η,-∂_iη} and the displayed densities for εQ−Y_i and εQ+Y_i are false as written."
        }
      ],
      "gaps": [
        {
          "location": "Step 1 codimension-one class, invoked in Step 4",
          "issue": "Step 1 constructs Z_{η,ρ} and proves its positivity and comparison only under the additional hypothesis that η itself is bounded. F002 supplies only a globally C¹, globally Lipschitz replacement agreeing with γ outside a transverse ball. The original assumptions do not imply γ is bounded (for example γ(x')=log(1+|x'|²) is admissible), and equality outside the ball then forces η to be unbounded as well. Thus Step 4 applies the Step 1 codimension-one lemmas outside their stated scope; the needed unbounded-graph extension is not established in the text."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Correct the tangential distributional derivative sign: use ∂_i u_0^η=μ_{η,∂_iη}, hence Y_i=Z_{η,∂_iη}; then εQ−Y_i and εQ+Y_i have initial densities ε−∂_iη and ε+∂_iη, respectively, which still yields |Y_i|≤εQ. Separately restate and prove Step 1's codimension-one existence, positivity and comparison under the hypotheses actually supplied by F002 (∇η∈L∞, without η∈L∞), including the fixed-t L∞ convergence S(t+δ)μ_{η,ρ}→S(t)μ_{η,ρ}; only then may Step 4 invoke those results for an unbounded replacement graph."
  },
  "verification_report": {
    "summary": "I checked the statement against the trusted F009/F002/F014 premises and audited the proof in order. The large-time strategy is coherent, but Step 4 contains a false tangential distributional derivative sign and applies the codimension-one construction outside the bounded-graph hypotheses under which that construction was stated and proved. Therefore the proof as written is not certifiable.",
    "critical_errors": [
      {
        "location": "Step 4, paragraph beginning 'Because η∈C¹' and the justification of (5)",
        "issue": "For u_0^η=1_{x_N≤η(x')}, distributional differentiation gives ⟨∂_i u_0^η,φ⟩=∫_{R^{N-1}} φ(y',η(y')) ∂_iη(y') dy'. Hence ∂_i u_0^η=μ_{η,∂_iη}, not μ_{η,-∂_iη}. Consequently the claimed identity Y_i=Z_{η,-∂_iη} and the displayed densities for εQ−Y_i and εQ+Y_i are false as written."
      }
    ],
    "gaps": [
      {
        "location": "Step 1 codimension-one class, invoked in Step 4",
        "issue": "Step 1 constructs Z_{η,ρ} and proves its positivity and comparison only under the additional hypothesis that η itself is bounded. F002 supplies only a globally C¹, globally Lipschitz replacement agreeing with γ outside a transverse ball. The original assumptions do not imply γ is bounded (for example γ(x')=log(1+|x'|²) is admissible), and equality outside the ball then forces η to be unbounded as well. Thus Step 4 applies the Step 1 codimension-one lemmas outside their stated scope; the needed unbounded-graph extension is not established in the text."
      }
    ]
  },
  "repair_hints": "Correct the tangential distributional derivative sign: use ∂_i u_0^η=μ_{η,∂_iη}, hence Y_i=Z_{η,∂_iη}; then εQ−Y_i and εQ+Y_i have initial densities ε−∂_iη and ε+∂_iη, respectively, which still yields |Y_i|≤εQ. Separately restate and prove Step 1's codimension-one existence, positivity and comparison under the hypotheses actually supplied by F002 (∇η∈L∞, without η∈L∞), including the fixed-t L∞ convergence S(t+δ)μ_{η,ρ}→S(t)μ_{η,ρ}; only then may Step 4 invoke those results for an unbounded replacement graph.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
