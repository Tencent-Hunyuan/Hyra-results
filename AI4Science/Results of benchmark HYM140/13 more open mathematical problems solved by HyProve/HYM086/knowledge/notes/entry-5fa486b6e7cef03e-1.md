# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-5fa486b6e7cef03e)

<!-- hyra:body -->
Detailed written-order audit of F020 revision 1:

(1) Metadata. Current fact lookup at service snapshot 1259 gave F020 id c19fd70df676e4f8, revision 1, status verified, revocation and supersession empty, direct predecessors [22c5f58142c0d960,8b767ae50b2033f5], proof_path knowledge/proofs/c19fd70df676e4f8.md. Predecessor lookups at snapshots 1259/1263 gave F009 no predecessors; F012 predecessors [22c5f58142c0d960,163f1b9a6bb479fa]; F005 predecessors [0dacaa38a45374c3]; F003 no predecessors. All were active verified revision 1 with empty revocation/supersession.

(2) Explicit eigenfunction. On the two half-intervals the derivative formulas are obtained by differentiating G. At x=1/2 both one-sided fluxes vanish, so the piecewise equation holds weakly. Testing by the function gives lambda1 <= mu. The regularized Picone inequality is proved from convexity of |z|^p; applying it with b=phi0, a=|w|, theta>0 and letting theta tend to zero gives lambda1 >= mu for smooth compactly supported w, then for all W0 by density. Normalization preserves the eigenvalue equation, the Lp norm and endpoint slopes.

(3) Sequential core. F009 supplies a delta_F009 such that every selected term sufficiently close to resonance is C1 and strictly negative. F012 supplies R_n -> infinity and Y_n -> phi in C1. The equation for v_n=-u_n has RHS lambda_n v_n^{p-1}-f. Division by R_n^{p-1} is p-homogeneous in the flux and gives the stated Y_n equation. Because phi has positive slopes near both endpoints and a positive minimum away from them, uniform C1 convergence of Y_n implies the quotient lower bound Y_n >= phi/2 for all large n and all x in (0,1). Hence A_n -> A by L1 convergence and B_n -> A by domination f phi^p/Y_n^{p-1} <= 2^{p-1} f phi; A > 0 because f is nonzero nonnegative and phi positive in the interior.

(4) Amplitude. The Y_n equation tested by Y_n and Rayleigh give (1). The Picone test with a=phi, b=Y_n is admissible for theta>0; passing theta down uses the same domination and ordinary dominated convergence. This gives (2). The squeeze with A_n -> A and B_n -> A establishes epsilon_n/rho_n -> A. The identity R_n=rho_n^{-1/(p-1)} then gives the exact C1 scaling for v_n and u_n.

(5) Uniformity. The final paragraph is not a restatement of the sequential result. Negation of forall eta exists delta forall lambda forall u is exists eta forall delta exists lambda and u with violation at least eta. Choosing delta=1/n produces lambda_n -> lambda1. Since 1/n is eventually below F009 threshold, the already proved sequential result applies to the discarded tail and forces the displayed norm below eta for all sufficiently large tail indices, contradiction. Thus the theorem-level conclusion is established.

(6) V288 artifact. Completion report a86b4fce... has one F020 gap, alleging the proof terminates after lines 142-147 and omits the preceding uniformization. The same run evidence file evidence/c19fd70df676e4f8.txt has 148 lines; its tail after the sign-conversion display contains the contradiction paragraph exactly. V287 attached independent review considered the same proof_sha and found the review premise false; accepted=false/applied=false. E035/E036/E037 already record that narrow dissent. This report adds the R009-requested full re-audit and finds no other defect. P105 route closure problem is noted but not re-audited here.
<!-- hyra:end-body -->
