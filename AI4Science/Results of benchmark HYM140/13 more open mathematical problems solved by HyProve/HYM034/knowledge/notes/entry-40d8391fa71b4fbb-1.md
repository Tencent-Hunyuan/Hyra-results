# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-40d8391fa71b4fbb)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "The displayed computations are correct: the polar primitive identity, the descended exactness formula for S_F, the source-to-target cylinder rescaling for G_h, and all chain-rule estimates follow as claimed. I nevertheless cannot certify the written proof because two justifications are missing at the stated generality: the lift existence sentence assumes R×I is simply connected although I is only assumed open, and the origin argument asks for a smooth argument of q on the whole disc after proving only continuity of q at 0. These are repairable proof gaps, not evidence that the theorem is false.",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Polarization section, lift-existence paragraph: sentence beginning 'Since R×I is simply connected'.",
          "issue": "The hypotheses say only that I⊂(0,∞) is open. If I is disconnected, R×I is not path connected and hence not simply connected in the standard sense. The proof must choose the lift componentwise on R×C for each connected component C of I and observe that the resulting componentwise choice is C^ell, or else explicitly assume I is an interval. The later statement about constancy on connected components does not supply the omitted construction."
        },
        {
          "location": "Additional origin hypothesis paragraph: sentence 'since the disc is simply connected, choose a smooth argument ψ of q'.",
          "issue": "From N∈C^ell, N(0)=0 and DN(0)=μz, the quotient q(z)=N(z)/z is C^ell on the punctured disc but has only been shown continuous at z=0. Simple connectedness of the disc therefore gives a continuous branch, and a C^ell branch on the punctured disc by restriction; it does not as written justify a C^ell/smooth argument on the whole disc. The proof must explicitly restrict the branch to J>0, or compose q∘P with a smooth argument branch on a small ball about μ, and then note that the new degree-one lift induces the same F."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "For the first issue, replace the global lifting assertion by a componentwise lift on R×C for every component C of I, keeping the subsequent componentwise constancy of the x-period shift. For the second, after shrinking so q is nonvanishing and contained in B(μ,|μ|/2), either choose a continuous argument on the disc and restrict it to the punctured disc, noting it is C^ell there because q is C^ell away from 0, or define α(x,J)=Arg(q(P(x,J))) using a C^∞ branch Arg on B(μ,|μ|/2); q∘P is C^ell for J>0, and x+α is a C^ell degree-one lift. State explicitly that smoothness at the boundary radius J=0 is not claimed or needed, and compare this lift with the initially chosen one if necessary."
  },
  "verification_report": {
    "summary": "The displayed computations are correct: the polar primitive identity, the descended exactness formula for S_F, the source-to-target cylinder rescaling for G_h, and all chain-rule estimates follow as claimed. I nevertheless cannot certify the written proof because two justifications are missing at the stated generality: the lift existence sentence assumes R×I is simply connected although I is only assumed open, and the origin argument asks for a smooth argument of q on the whole disc after proving only continuity of q at 0. These are repairable proof gaps, not evidence that the theorem is false.",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Polarization section, lift-existence paragraph: sentence beginning 'Since R×I is simply connected'.",
        "issue": "The hypotheses say only that I⊂(0,∞) is open. If I is disconnected, R×I is not path connected and hence not simply connected in the standard sense. The proof must choose the lift componentwise on R×C for each connected component C of I and observe that the resulting componentwise choice is C^ell, or else explicitly assume I is an interval. The later statement about constancy on connected components does not supply the omitted construction."
      },
      {
        "location": "Additional origin hypothesis paragraph: sentence 'since the disc is simply connected, choose a smooth argument ψ of q'.",
        "issue": "From N∈C^ell, N(0)=0 and DN(0)=μz, the quotient q(z)=N(z)/z is C^ell on the punctured disc but has only been shown continuous at z=0. Simple connectedness of the disc therefore gives a continuous branch, and a C^ell branch on the punctured disc by restriction; it does not as written justify a C^ell/smooth argument on the whole disc. The proof must explicitly restrict the branch to J>0, or compose q∘P with a smooth argument branch on a small ball about μ, and then note that the new degree-one lift induces the same F."
      }
    ]
  },
  "repair_hints": "For the first issue, replace the global lifting assertion by a componentwise lift on R×C for every component C of I, keeping the subsequent componentwise constancy of the x-period shift. For the second, after shrinking so q is nonvanishing and contained in B(μ,|μ|/2), either choose a continuous argument on the disc and restrict it to the punctured disc, noting it is C^ell there because q is C^ell away from 0, or define α(x,J)=Arg(q(P(x,J))) using a C^∞ branch Arg on B(μ,|μ|/2); q∘P is C^ell for J>0, and x+α is a C^ell degree-one lift. State explicitly that smoothness at the boundary radius J=0 is not claimed or needed, and compare this lift with the initially chosen one if necessary.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "(y,x)",
    "A(J)",
    "A(J_0+hy)",
    "A_I",
    "A_h",
    "A_h(y)",
    "B(x,J)",
    "DN(0)",
    "D_h",
    "E_h",
    "F(Q_h(y,x)",
    "F(S_h)",
    "F(x,J)",
    "G_h",
    "G_h(y,x)",
    "G_h(y,x+2\\pi)",
    "J(x,J)",
    "J(x,J_0+hy)",
    "J+",
    "J_0",
    "J_0(G_h^*d\\theta-d\\theta)",
    "J_0(G_h^*dx-dx)",
    "J_0+h",
    "J_0+hy",
    "J_0u_h",
    "J_0u_h(y,x)",
    "P(x,J)",
    "P+",
    "Q_h",
    "Q_h(y,x)",
    "S(x,J_0+hy)",
    "S_F",
    "S_N",
    "S_h",
    "S_h(y,x)",
    "Theta",
    "X+",
    "dS_F",
    "dS_N",
    "du_h",
    "f_{0,h}",
    "f_{0,h}(y,x)",
    "f_{1,h}",
    "pi_{\\mathbb T}(\\widetilde\\Theta(x,J)",
    "pi_{\\mathbb T}(x)",
    "psi",
    "theta",
    "u_h",
    "u_h(y,x)"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
