# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-eaea3e75df216f39)

<!-- hyra:body -->
Precise asymptotic obstruction (not submitted as a fact; not a PDE solution):

Take sigma∈C_c^∞(R^2) even radial with ∫sigma=1 and ∂_{11}(sigma*tilde sigma)(0)≠0; this last condition holds because the second derivative equals -∫|∂_1sigma|^2. Set J=sigma*tilde sigma and S=sigma, with torus periodization at small scales. Choose even nonnegative χ,ζ∈C_c^∞(R) and define F(x)=x_1χ(x_1)ζ(x_2), G(x)=x_1χ(x_1)x_2ζ(x_2). Then ∫F=0, M_1:=∫x_1F>0, and -∫F∂_2G=-(1/2)(∫x_1^2χ^2)(∫ζ^2)<0, so the coefficient K below is nonzero.

Let p_j=(2^{-j},1/2). Choose integers N_j recursively so large that N_j≫2^j, N_j≫N_{j-1}^3, the finitely many previously built smooth blocks have commutators <1 at scale 1/N_j, and
N_j/j^3 ≫ ∑_{l<j} l^{-2}N_l^3+1.
Put M_j=N_j^{3/2} (or nearest integer from perfect-square N_j), a_j=c_j=1/j, and
u(x)=∑_j a_j M_jF(M_j(x-p_j)), ψ(x)=∑_j c_jG(M_j(x-p_j)), b=∇^⊥ψ.
The supports are disjoint and away from the torus boundary. Then u∈L^2 and b∈L^2 because ∑j^{-2}<∞, while u∉H^1 because ∑j^{-2}M_j^2=∞.

For a single block at scale M with N<M and λ=N/M, write s=N(x-p). Then
J_{1/N}u_block(x)=a(N^2/M)H_λ^J(s), H_λ^J(s)=∫J(s-λz)F(z)dz.
Since ∫F=0, symmetry of J gives ∇H_λ^J(0)=-λ(∫zF)·∇∇J(0)+O(λ^2), so inside the original block ∇J_{1/N}u_block has size aN^4/M^2. Therefore its self commutator contribution is
C_{j,j}~K a_j^2 c_j N_j^4/M_j^2 = K j^{-3}N_j,
with K≠0. The positive energy uses S rather than J:
S_{1/N}u_block(x)=a(N^2/M)H_λ^S(s), H_λ^S(s)=O(λ), ∇_sH_λ^S(s)=O(λ), hence
D_{j,j}~C_D a_j^2 N_j^6/M_j^4 = C_D j^{-2}
when M_j=N_j^{3/2}. For l<j the new cutoff is much finer than block l; choose N_j so D_{l}→a_l^2M_l^2∥∇F∥_2^2 and C_l→0. The recursive choice makes past Dirichlet energy ∑_{l<j}l^{-2}N_l^3=o(j^{-3}N_j). For m>j, λ=N_j/M_m≪1; self/cross commutators and Dirichlet contributions are O(N_j^4/(mN_m^3)) and O(N_j^6/(m^2N_m^6)) respectively, and the recursion N_{m}≫N_{m-1}^3 makes their sums negligible. Compact support of J,S and N_j≫2^j remove past/current cross terms; future cross terms are covered by the displayed estimates. Along ε_j=1/N_j one obtains |C_{ε_j}|/D_{ε_j}→∞ while u,b satisfy the assumed spatial L2/divergence-free hypotheses and u∉H^1.

This shows the exact estimate needed to close the mollified energy argument is not a consequence of the hypotheses alone. It is not an example solving the PDE; for a genuine solution the identity would instead require D≈C+bounded endpoint term, so the obstruction suggests looking for either a PDE-specific exclusion of such frequency cascades or for a construction that enforces the cascade identities.
<!-- hyra:end-body -->
