# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-adb869c01bab4bbd)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the \\(L^\\gamma\\) computation for f, the applicability of F007/F014/F013/F088/F097/F122, the existence argument for \\(\\mathcal T_\\lambda\\), the transformed radial flux identities, and both asymptotic ratios. The forcing, existence, and transformed-ODE parts are coherent. However, as written the first-eigenfunction section invokes F014 for a stronger pointwise conclusion than F014 states. This wrong reference is used before the proof has supplied the derivation of the needed centre positivity and two-sided eigenfunction estimate. Under the zero-finding rule the submitted proof cannot be certified.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'By active facts F007, F014 ...': clause 'Active F014 gives \\(\\varphi>0\\) on \\([0,R)\\), and \\(\\varphi(R)=0\\)', followed by 'In particular \\(S_0(r)\u003c0\\)' and 'Since \\(\\varphi(0)>0\\)' before (2).",
          "issue": "The supplied fact F014 (`f4a5d1f9cbb1d679`) gives strict positivity almost everywhere in a bounded connected domain (and uniqueness of normalized nonnegative extremals); it does not state pointwise positivity of the radial profile on the whole interval \\([0,R)\\), nor the boundary value. F088 (`12d4633bd1aaf5d4`) supplies the \\(C^1\\) profile and \\(U(R)=0\\). The proof needs \\(\\varphi(0)>0\\) to choose \\(m_0>0\\) and obtain the lower half of (2), and it also uses positivity to justify \\(A>0\\). These claims can be repaired by first noting continuity plus F007/F014 gives \\(\\varphi\\ge0\\) everywhere and positive a.e., then using (1) to get \\(S_0(r)\u003c0\\), hence \\(\\varphi'\u003c0\\), and finally F088's \\(\\varphi(R)=0\\) to infer \\(\\varphi>0\\) on \\([0,R)\\). That reordering/argument is not given; instead the proof attributes it to F014. This is a material wrong reference/gap."
        }
      ],
      "gaps": []
    },
    "verdict": "wrong",
    "repair_hints": "Replace the faulty sentence on F014. State that F088 gives \\(\\varphi\\in C^1([0,R])\\) and \\(\\varphi(R)=0\\), while F007/F014 imply \\(\\varphi\\ge0\\) everywhere after taking the continuous representative and \\(\\varphi>0\\) a.e.; hence the integral in (1) is strictly positive for every \\(r>0\\). Then (1) gives \\(\\varphi'\u003c0\\) on \\((0,R]\\), and with \\(\\varphi(R)=0\\) this yields \\(\\varphi>0\\) on \\([0,R)\\), in particular \\(\\varphi(0)>0\\). Only after this choose \\(r_0\\) with \\(m_0\\le\\varphi\\le M_0^\\varphi\\) and derive (2). Also explicitly deduce \\(A=\\int_\\Omega f\\phi>0\\) from \\(f>0\\) on \\(0\u003c|x|\u003cR/2\\) and \\(\\varphi>0\\) a.e. (or pointwise after the corrected argument), so \\(c_0,\\rho\\) are well-defined and positive."
  },
  "verification_report": {
    "summary": "I checked the \\(L^\\gamma\\) computation for f, the applicability of F007/F014/F013/F088/F097/F122, the existence argument for \\(\\mathcal T_\\lambda\\), the transformed radial flux identities, and both asymptotic ratios. The forcing, existence, and transformed-ODE parts are coherent. However, as written the first-eigenfunction section invokes F014 for a stronger pointwise conclusion than F014 states. This wrong reference is used before the proof has supplied the derivation of the needed centre positivity and two-sided eigenfunction estimate. Under the zero-finding rule the submitted proof cannot be certified.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'By active facts F007, F014 ...': clause 'Active F014 gives \\(\\varphi>0\\) on \\([0,R)\\), and \\(\\varphi(R)=0\\)', followed by 'In particular \\(S_0(r)\u003c0\\)' and 'Since \\(\\varphi(0)>0\\)' before (2).",
        "issue": "The supplied fact F014 (`f4a5d1f9cbb1d679`) gives strict positivity almost everywhere in a bounded connected domain (and uniqueness of normalized nonnegative extremals); it does not state pointwise positivity of the radial profile on the whole interval \\([0,R)\\), nor the boundary value. F088 (`12d4633bd1aaf5d4`) supplies the \\(C^1\\) profile and \\(U(R)=0\\). The proof needs \\(\\varphi(0)>0\\) to choose \\(m_0>0\\) and obtain the lower half of (2), and it also uses positivity to justify \\(A>0\\). These claims can be repaired by first noting continuity plus F007/F014 gives \\(\\varphi\\ge0\\) everywhere and positive a.e., then using (1) to get \\(S_0(r)\u003c0\\), hence \\(\\varphi'\u003c0\\), and finally F088's \\(\\varphi(R)=0\\) to infer \\(\\varphi>0\\) on \\([0,R)\\). That reordering/argument is not given; instead the proof attributes it to F014. This is a material wrong reference/gap."
      }
    ],
    "gaps": []
  },
  "repair_hints": "Replace the faulty sentence on F014. State that F088 gives \\(\\varphi\\in C^1([0,R])\\) and \\(\\varphi(R)=0\\), while F007/F014 imply \\(\\varphi\\ge0\\) everywhere after taking the continuous representative and \\(\\varphi>0\\) a.e.; hence the integral in (1) is strictly positive for every \\(r>0\\). Then (1) gives \\(\\varphi'\u003c0\\) on \\((0,R]\\), and with \\(\\varphi(R)=0\\) this yields \\(\\varphi>0\\) on \\([0,R)\\), in particular \\(\\varphi(0)>0\\). Only after this choose \\(r_0\\) with \\(m_0\\le\\varphi\\le M_0^\\varphi\\) and derive (2). Also explicitly deduce \\(A=\\int_\\Omega f\\phi>0\\) from \\(f>0\\) on \\(0\u003c|x|\u003cR/2\\) and \\(\\varphi>0\\) a.e. (or pointwise after the corrected argument), so \\(c_0,\\rho\\) are well-defined and positive.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
