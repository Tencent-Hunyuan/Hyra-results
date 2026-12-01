# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-c318a39b338f4afa)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I read the proof in its written order and checked the cited predecessor uses against the supplied snapshot. The rescaling Hbar/A is consistent with F015 and F027, and F033 gives the stated definition and positivity needed for B_A(d). The construction itself is invalid: its doubled long segment uses a false symmetry of V. In addition, the connector time bound omits control of escape intervals near critical points, the winding classification is invoked only as a standard result, and the final F057 contradiction lacks a strict margin. Thus the proof does not establish the candidate.",
      "critical_errors": [
        {
          "location": "Paragraph after (8), beginning: Let D^sigma be the coordinate-swapped displacement.",
          "issue": "The claim that V is swap-equivariant is false. For σ(x1,x2)=(x2,x1), one has V(σx)=(-sin x2 cos x1, cos x2 sin x1)=-σV(x). Therefore s↦σγ(s) is not admissible for z'=V(z)+εa with |a|≤1; a translation by a period cannot change this. The admissible time reversal s↦σγ(S-s) has displacement -D^sigma with control -σa read backwards, not D^sigma. Hence the alleged second long block, and consequently (9)-(15) and the loop-erasure conclusion, are unavailable."
        },
        {
          "location": "Device 1, sentence: A simple closed curve on a cylinder has winding -1, 0, or +1.",
          "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. This classification is used to force every terminal piece to have winding in {-1,0,1} and then n_+≥N. The proof supplies only the phrase 'standard classification', not an elementary argument, an active signed fact, or a checked external result."
        }
      ],
      "gaps": [
        {
          "location": "Device 3, construction of a path to a saddle in time O(ε^-3).",
          "issue": "The steps with G≥ε/2 are shown to decrease |H| by at least cε^3, but the preceding rule for G\u003cε/2 allows an arbitrary fixed control and only bounds the duration of each such escape by O(1). It does not show that these escape intervals do not increase |H|, nor does it bound their number by O(ε^-3). Thus the claimed O(ε^-3) iteration count and total time to reach H=0 or a saddle are not justified as written."
        },
        {
          "location": "Final paragraph, application of F057 with rho=delta/2.",
          "issue": "The upper estimate is written as T_Aj≤2L_j+b-delta/2, while F057 with rho=delta/2 gives only T_Aj≥2L_j+b-delta/2. Equality is not excluded, so no contradiction follows from these inequalities as stated. A strict margin is needed."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Replace the false swap step with a genuinely admissible construction of a second long block producing the required diagonal reward and transverse cancellation; the simple swap is anti-equivariant, and its time reversal gives -D^sigma rather than D^sigma. If the loop-erasure device is retained, supply an explicit elementary proof or acceptable citation for the cylinder winding classification and make the overlap-cutting procedure rigorous. In the connector lemma, choose controls near critical points so that |H| is monotone (or separately bound the number and effect of escape intervals), proving the asserted O(ε^-3) bound. Finally, for the liminf argument apply F057 with a smaller rho or obtain a strict inequality, e.g. choose rho=delta/4 and A large enough that M A^-1/4≤delta/4."
  },
  "verification_report": {
    "summary": "I read the proof in its written order and checked the cited predecessor uses against the supplied snapshot. The rescaling Hbar/A is consistent with F015 and F027, and F033 gives the stated definition and positivity needed for B_A(d). The construction itself is invalid: its doubled long segment uses a false symmetry of V. In addition, the connector time bound omits control of escape intervals near critical points, the winding classification is invoked only as a standard result, and the final F057 contradiction lacks a strict margin. Thus the proof does not establish the candidate.",
    "critical_errors": [
      {
        "location": "Paragraph after (8), beginning: Let D^sigma be the coordinate-swapped displacement.",
        "issue": "The claim that V is swap-equivariant is false. For σ(x1,x2)=(x2,x1), one has V(σx)=(-sin x2 cos x1, cos x2 sin x1)=-σV(x). Therefore s↦σγ(s) is not admissible for z'=V(z)+εa with |a|≤1; a translation by a period cannot change this. The admissible time reversal s↦σγ(S-s) has displacement -D^sigma with control -σa read backwards, not D^sigma. Hence the alleged second long block, and consequently (9)-(15) and the loop-erasure conclusion, are unavailable."
      },
      {
        "location": "Device 1, sentence: A simple closed curve on a cylinder has winding -1, 0, or +1.",
        "issue": "Hard Prohibition P5: vague gesture at classical result without specific citation. This classification is used to force every terminal piece to have winding in {-1,0,1} and then n_+≥N. The proof supplies only the phrase 'standard classification', not an elementary argument, an active signed fact, or a checked external result."
      }
    ],
    "gaps": [
      {
        "location": "Device 3, construction of a path to a saddle in time O(ε^-3).",
        "issue": "The steps with G≥ε/2 are shown to decrease |H| by at least cε^3, but the preceding rule for G\u003cε/2 allows an arbitrary fixed control and only bounds the duration of each such escape by O(1). It does not show that these escape intervals do not increase |H|, nor does it bound their number by O(ε^-3). Thus the claimed O(ε^-3) iteration count and total time to reach H=0 or a saddle are not justified as written."
      },
      {
        "location": "Final paragraph, application of F057 with rho=delta/2.",
        "issue": "The upper estimate is written as T_Aj≤2L_j+b-delta/2, while F057 with rho=delta/2 gives only T_Aj≥2L_j+b-delta/2. Equality is not excluded, so no contradiction follows from these inequalities as stated. A strict margin is needed."
      }
    ]
  },
  "repair_hints": "Replace the false swap step with a genuinely admissible construction of a second long block producing the required diagonal reward and transverse cancellation; the simple swap is anti-equivariant, and its time reversal gives -D^sigma rather than D^sigma. If the loop-erasure device is retained, supply an explicit elementary proof or acceptable citation for the cylinder winding classification and make the overlap-cutting procedure rigorous. In the connector lemma, choose controls near critical points so that |H| is monotone (or separately bound the number and effect of escape intervals), proving the asserted O(ε^-3) bound. Finally, for the liminf argument apply F057 with a smaller rho or obtain a strict inequality, e.g. choose rho=delta/4 and A large enough that M A^-1/4≤delta/4.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
