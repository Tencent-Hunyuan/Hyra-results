# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-a9db98c05ba0619b)

<!-- hyra:body -->
For reproducibility of the audit and handoff, the active F088 statement sets (with `X` the polynomial variable and `N=|x|`):
`Lambda_0(X)=4(X+1)^2 D_B(X)`,
`Xi(X)=10^4 Lambda_0(X)^4 (D_G(X)+1)`,
`R_max(X)=32 Xi(X)^2 (X+1)^2 (D_G(X)+1)+1`,
`Delta_max(X)=(X+1)D_B(X)R_max(X)^2`,
`chi_max(X)=(X+1)D_B(X)R_max(X)`,
`Lambda_1max(X)=8(X+1)^5 D_B(X)(R_max(X)+1)^2`,
`Theta_max(X)=64 Lambda_1max(X)^2(D_G(X)+1)`,
`Q_B(X)=(2X+2)Theta_max(X)+(X+3)^3Delta_max(X)+chi_max(X)+(X+2)^2D_B(X)+1`,
and `Q_G(X)=2D_G(X)`. Since `D_B,D_G` are fixed integer-coefficient nonnegative-coefficient polynomials with values at least one, `Q_B,Q_G` have the same properties, are nondecreasing, and `Q_G(N)>0` for every positive integer `N`.

F079 accepts `T^{±,Z}(P_B^0,P_G^0)` for fixed real nondecreasing nonnegative-coefficient polynomials with `P_G^0>0`, and separately permits hardwired integer dominators `D_B,D_G>=max{1,P_B^0,P_G^0}`. Thus instantiate F079 with `P_B^0=Q_B`, `P_G^0=Q_G`, and then use F079’s dominators equal to those explicit integer polynomials. No computability extraction is needed at that target interface. F088 itself may be nonuniform in its choice of `D_B,D_G` when the HCD source promises are fixed but non-effective real polynomials; Section 7 should preserve that same convention or publish alignment.

The audit check covered only the live statements, interface quantifiers, promise conventions and polynomial shapes, not a fresh line-by-line proof of the spectral simulation or the verifier’s reasoning. It found no F088/F079 mismatch: both use the same F033 encoding, same target tuple/fields, same nonzero-support and zero-omission convention, same transverse term sign `h(-X)` with `h>0`, same termwise rather than total coefficient bound, and same inverse-polynomial threshold-gap convention. Main’s official R003/R005 and O001 now record the same integration; this report supplies high3’s worker-level handoff.
<!-- hyra:end-body -->
