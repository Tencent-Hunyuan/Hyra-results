# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-0cd6d04bac50425b)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the statement and proof text. The cited predecessor facts have matching hypotheses: the interior-p2 case, the uniqueness/support/radial formula at p1, the exclusion of p2 from the supporting hyperplane, the transfer of two interior K-points, and the continuity upgrade away from line-boundaries. The scalar comparison at the end is valid. However, in the boundary case the proof twice uses r_L(u)=c, and hence L on the line is [0,c]u, merely from p2=cu being a boundary point. Since the base point 0 is also on the boundary of L, this is not a definitional consequence and is false without an additional supporting-hyperplane argument using uniqueness of H. The proof only supplies that argument for points strictly between 0 and p2, not for possible continuation past p2. This missing justification is used to rule out p2 in K, to derive the line sections, and to obtain equations (1) and (2).",
      "critical_errors": [],
      "gaps": [
        {
          "location": "Boundary case, paragraph \"We first show p2 not in K\": assertion \"contradicting p2 in boundary L, for which r_L(u)=c\".",
          "issue": "The equality r_L(u)=c is not justified at this point. A boundary point p2 on a chord through another boundary point 0 need not be the endpoint in the positive direction. Although the missing claim follows here from uniqueness of the supporting hyperplane H and p2 not in H, the proof must exclude r_L(u)>c by taking a supporting hyperplane at p2 and observing it would be constant on the longer segment and hence a second support at 0. This justification is absent; the later paragraph only proves interior points of [0,p2] are interior."
        },
        {
          "location": "Boundary case, paragraph beginning \"On the line through u, F038 at 0 and p2 in boundary L give ...\" and the following F011 chord computation.",
          "issue": "The asserted line section L on that line equals [0,c]u again depends on the unproved endpoint equality r_L(u)=c. Without it the source-p2 L chord is not shown to be the interval [-c,0] in the oriented coordinate, so equation (2), and consequently equation (3), is not established."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Before using r_L(u)=c, move the later supporting-hyperplane paragraph earlier and state it for an arbitrary endpoint z in L not in H: every point of the open segment (0,z) is interior. If d:=r_L(u)>c, compactness gives z=du in L, and since u has positive inner product with the inward normal, z is not in H; then p2 is an interior point of [0,z] and the paragraph would imply p2 is interior to L, contradicting p2 in the boundary. Equivalently, a supporting hyperplane at p2 would be constant on [0,z] and hence support L at 0, contradicting uniqueness of H. Place this argument before the attempt to rule out p2 in K and before asserting the line sections; the remaining argument then goes through."
  },
  "verification_report": {
    "summary": "I checked the statement and proof text. The cited predecessor facts have matching hypotheses: the interior-p2 case, the uniqueness/support/radial formula at p1, the exclusion of p2 from the supporting hyperplane, the transfer of two interior K-points, and the continuity upgrade away from line-boundaries. The scalar comparison at the end is valid. However, in the boundary case the proof twice uses r_L(u)=c, and hence L on the line is [0,c]u, merely from p2=cu being a boundary point. Since the base point 0 is also on the boundary of L, this is not a definitional consequence and is false without an additional supporting-hyperplane argument using uniqueness of H. The proof only supplies that argument for points strictly between 0 and p2, not for possible continuation past p2. This missing justification is used to rule out p2 in K, to derive the line sections, and to obtain equations (1) and (2).",
    "critical_errors": [],
    "gaps": [
      {
        "location": "Boundary case, paragraph \"We first show p2 not in K\": assertion \"contradicting p2 in boundary L, for which r_L(u)=c\".",
        "issue": "The equality r_L(u)=c is not justified at this point. A boundary point p2 on a chord through another boundary point 0 need not be the endpoint in the positive direction. Although the missing claim follows here from uniqueness of the supporting hyperplane H and p2 not in H, the proof must exclude r_L(u)>c by taking a supporting hyperplane at p2 and observing it would be constant on the longer segment and hence a second support at 0. This justification is absent; the later paragraph only proves interior points of [0,p2] are interior."
      },
      {
        "location": "Boundary case, paragraph beginning \"On the line through u, F038 at 0 and p2 in boundary L give ...\" and the following F011 chord computation.",
        "issue": "The asserted line section L on that line equals [0,c]u again depends on the unproved endpoint equality r_L(u)=c. Without it the source-p2 L chord is not shown to be the interval [-c,0] in the oriented coordinate, so equation (2), and consequently equation (3), is not established."
      }
    ]
  },
  "repair_hints": "Before using r_L(u)=c, move the later supporting-hyperplane paragraph earlier and state it for an arbitrary endpoint z in L not in H: every point of the open segment (0,z) is interior. If d:=r_L(u)>c, compactness gives z=du in L, and since u has positive inner product with the inward normal, z is not in H; then p2 is an interior point of [0,z] and the paragraph would imply p2 is interior to L, contradicting p2 in the boundary. Equivalently, a supporting hyperplane at p2 would be constant on [0,z] and hence support L at 0, contradicting uniqueness of H. Place this argument before the attempt to rule out p2 in K and before asserting the line sections; the remaining argument then goes through.",
  "run_id": "redacted-run",
  "undefined_symbols": [
    "alpha",
    "p_1",
    "p_2",
    "p_2+t",
    "p_j",
    "r_+",
    "r_+u",
    "r_K(-u)",
    "r_K(u)",
    "r_L(u)"
  ],
  "stage": "verification"
}
<!-- hyra:end-body -->
