# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-af5a0dfdd5df47fa)

<!-- hyra:body -->
{
  "accepted": false,
  "published": false,
  "fact_id": null,
  "verdict": "wrong",
  "raw_verification": {
    "verification_report": {
      "summary": "I checked the fibre reduction, the Gershgorin localization of the ground eigenvalue, the expansion recursion, the min-max gap estimate, and the overlap estimates. The fibre matrix and displayed expansion coefficients are consistent with the eigenvalue equations. Nevertheless, the proof as written omits the common -2L term in the identification of chi_L, and the componentwise nonnegativity assertion lacks a complete justification in one fibre case. Therefore the candidate is not accepted as written.",
      "critical_errors": [
        {
          "location": "Paragraph beginning 'Taking eta_u(L)=...' in the diagonal correction; displayed formula for the corrected constant chi_L",
          "issue": "Immediately above, E^0_{pr}=-2L+C_L+Up+Vr+Wpr+O(L^-4). After subtracting eta_u(2p-1)+eta_v(2r-1), the constant before comparison with chi_L and alpha_L Z_uZ_v is -2L+C_L+eta_u+eta_v. Hence the matching value is chi_L=-2L+C_L+eta_u+eta_v-alpha_L=-2L+C_L+(U+V)/2+W/4. The proof instead writes chi_L=C_L+eta_u+eta_v-alpha_L=C_L+(U+V)/2+W/4, which expands to 2-3/(2L)-13/(16L^2)-487/(64L^3), not the stated chi_L=-2L+2-3/(2L)-13/(16L^2)-487/(64L^3). Thus the asserted diagonal comparison for (A) does not follow as written."
        }
      ],
      "gaps": [
        {
          "location": "Paragraph after equations (1)--(4): 'these equations imply xi,upsilon,omega>=0'",
          "issue": "The parenthetical sign argument is incomplete. In the case p=0 and r=1, if omega\u003c0 then (2) gives xi=omega/(2L+bar b-delta)\u003c0 and (3) gives upsilon=q/(2L+bar c-delta)>0; since p=0, the right-hand side of (4) is r*xi+p*upsilon=xi\u003c0, so (4) does not contradict a nonnegative right-hand side. One must separately combine (2) and (4) to force omega=0 in this case, or provide a fully justified Perron-Frobenius argument, before using componentwise nonnegativity."
        }
      ]
    },
    "verdict": "wrong",
    "repair_hints": "Restore the common -2L term in the chi_L computation and recompute the final diagonal matching. Also supply a complete proof of the tail nonnegativity claim, including the p=0,r=1 case, or eliminate reliance on z=a dot a' >=0 by deriving the overlap estimates directly from the real vector formula and Cauchy's inequality. Recheck (A) and (B) after these corrections."
  },
  "verification_report": {
    "summary": "I checked the fibre reduction, the Gershgorin localization of the ground eigenvalue, the expansion recursion, the min-max gap estimate, and the overlap estimates. The fibre matrix and displayed expansion coefficients are consistent with the eigenvalue equations. Nevertheless, the proof as written omits the common -2L term in the identification of chi_L, and the componentwise nonnegativity assertion lacks a complete justification in one fibre case. Therefore the candidate is not accepted as written.",
    "critical_errors": [
      {
        "location": "Paragraph beginning 'Taking eta_u(L)=...' in the diagonal correction; displayed formula for the corrected constant chi_L",
        "issue": "Immediately above, E^0_{pr}=-2L+C_L+Up+Vr+Wpr+O(L^-4). After subtracting eta_u(2p-1)+eta_v(2r-1), the constant before comparison with chi_L and alpha_L Z_uZ_v is -2L+C_L+eta_u+eta_v. Hence the matching value is chi_L=-2L+C_L+eta_u+eta_v-alpha_L=-2L+C_L+(U+V)/2+W/4. The proof instead writes chi_L=C_L+eta_u+eta_v-alpha_L=C_L+(U+V)/2+W/4, which expands to 2-3/(2L)-13/(16L^2)-487/(64L^3), not the stated chi_L=-2L+2-3/(2L)-13/(16L^2)-487/(64L^3). Thus the asserted diagonal comparison for (A) does not follow as written."
      }
    ],
    "gaps": [
      {
        "location": "Paragraph after equations (1)--(4): 'these equations imply xi,upsilon,omega>=0'",
        "issue": "The parenthetical sign argument is incomplete. In the case p=0 and r=1, if omega\u003c0 then (2) gives xi=omega/(2L+bar b-delta)\u003c0 and (3) gives upsilon=q/(2L+bar c-delta)>0; since p=0, the right-hand side of (4) is r*xi+p*upsilon=xi\u003c0, so (4) does not contradict a nonnegative right-hand side. One must separately combine (2) and (4) to force omega=0 in this case, or provide a fully justified Perron-Frobenius argument, before using componentwise nonnegativity."
      }
    ]
  },
  "repair_hints": "Restore the common -2L term in the chi_L computation and recompute the final diagonal matching. Also supply a complete proof of the tail nonnegativity claim, including the p=0,r=1 case, or eliminate reliance on z=a dot a' >=0 by deriving the overlap estimates directly from the real vector formula and Cauchy's inequality. Recheck (A) and (B) after these corrections.",
  "run_id": "redacted-run",
  "stage": "verification"
}
<!-- hyra:end-body -->
