# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-e4f4b0555aba62eb)

<!-- hyra:body -->
Version-bound manual audit details (text-only).

F091 (`61f7a108a8740de2`, revision 1). I checked the full proof parameters: smooth-wall facts; choices of r,q,rho_c,epsilon,lambda,beta,sigma_c,a_c,N_c; the block/passive dimensions and inequalities M_b>=36lambda, m>=n/2, M>=n/4, Mm>=n^2/8, L_n<R_n, ML_n<=lambda, s_n>=8(r+1); one-dimensional T_0/T_L/T_R estimates; eta(E_n)>rho_c and nu(E_n)>rho_c; covariance diagonalisation and sigma_n>=sigma_c; whitening gradient formula; and the sign-fiber count and final mass algebra. The only defect found is in the subset-sum gradient paragraph.

The original definition is
$Y_{n,i}(x,p)=\psi_{s_n}(|x_i|-1-C_n|p|^2)$.
For a sign-orbit midpoint z with passive coordinates zero, the actual argument is $\widehat q_i=|z_i|-1$. The proof introduces
$q_i=|z_i|-1-C_n\sum_{j\ne i}z_j^2$.
For $i\in I$, $|z_i|>1+L_n$ and $|z_j|\le1+R_n$ on $I$, so
$q_i>L_n-C_n(r-1)(1+R_n)^2=C_n(1+R_n)^2+u_n>u_n$
because $L_n=C_nr(1+R_n)^2+u_n$. Hence $\widehat q_i\ge q_i>u_n=1/s_n$; therefore $Y_{n,i}(z)\ge a_0$ and $\widehat a_i=\psi'_{s_n}(\widehat q_i)\ge\psi'_{s_n}(q_i)=a_i\ge s_n/2$. For $i\notin I$, $\widehat q_i=-1$, so $Y_{n,i}(z)=0$ and $\widehat a_i=0$.

Let $i_0$ maximise actual $Y_{n,i}$. The weight bound in the proof uses only maximality and $Y_{n,i_0}(z)\ge a_0$, so it remains valid. Differentiating the actual W at p=0 gives

$$
\epsilon_0\partial_{x_{i_0}}W_n(z)
=|h_n'(z_{i_0})|+p_{i_0}\widehat a_{i_0},
$$

since $Y_{n,j}$ has no dependence on $x_{i_0}$ when $j\ne i_0$. Thus

$$
\epsilon_0\partial_{x_{i_0}}W_n(z)\ge p_{i_0}a_{i_0}
\ge p_{i_0}a_{i_0}-2C_nt_0\sum_{j\in I,j\ne i_0}p_ja_j.
$$

The proof's displayed inequality is therefore true, but the written justification by differentiating is not: the subtracted active-coupling term is absent under the actual definition. Replacing the paragraph by this derivation preserves all downstream inequalities and constants.

F046 (`867a4b65bd584074`, revision 1). I checked the compactness proof for potential sublevels, Markov set E, shrink mass calculation, Caratheodory/Borel argument, convexity bound R(x)<=gamma S/(1-gamma) on A=conv(gamma E), explicit gamma constants, and use of F016 to convert radial to Euclidean. No intrinsic defect found. I did not re-open the proofs of predecessors F021 and F016 in this audit.

F092 (`c7857112cf11ece7`, revision 1). I checked that its definition of d_n(c) matches PROBLEM.md exactly and that the bridge chooses N=max of F091/F046 thresholds. The strict F091 witness bound gives infimum at least A_c n^2; F046 gives each inner infimum at most B_c n^2 hence the supremum at most B_c n^2. The only dependency concern is the F091 proof-text defect above. This audit does not certify service internals or run any computation.
<!-- hyra:end-body -->
