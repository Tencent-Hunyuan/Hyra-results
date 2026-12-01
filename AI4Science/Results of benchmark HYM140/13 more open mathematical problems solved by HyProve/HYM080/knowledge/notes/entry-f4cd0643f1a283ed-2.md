# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f4cd0643f1a283ed)

<!-- hyra:body -->
Cleaned C008 notes (private certainty is not implied; only F005 is active from this round).

1. Sliding computation. Fix a transverse direction and h>0. Vertical bracketing gives gamma(y+h)-gamma(y) <= Lh+2A because both graphs lie in the same A-vertical strip. To improve 2A by comparison, set v(t,y,z)=u^gamma(t,y+h,z+Lh+q(t)). At t=0, v(0)<=u(0) is equivalent to q(0) >= sup_y[gamma(y+h)-gamma(y)-Lh], so q(0)=2A works. For t>0,
   v_t-Delta v-f(v) = q'(t) u_z(t,y+h,z+Lh+q(t)).
If q decreases (the desired direction) and the foundational vertical monotonicity u_z<0 holds, the right side is positive. For the forward parabolic equation, a supersolution with smaller initial data need not stay below a solution; the corresponding difference z=u-v satisfies z_t-Delta z-cz = -q'u_z <0, which allows an interior zero to be crossed. Hence this route cannot prove C008.

2. Time-shift bracketing. One might try to replace the A-vertical bracket by a tau-time bracket and then compare finite differences of X^eta at times t-tau and t+tau. But for the one-dimensional heat step U(t,z)=P(B_t>=z), vertical translation gives U(t,z-A). As z->-infinity, U(t,z-A) is closer to 1 than U(t+tau,z) for every tau>0 because the Gaussian lower-tail error has the smaller diffusion time t. Thus the global comparison U(t,z-A)<=U(t+tau,z) fails at t>0. More generally, at a positive time t0, u^{eta+A}(t0)<=u^eta(t0+tau) cannot hold pointwise over the whole space. A repaired variant would need to work only on a moving region u<=lambda0, which is a moving-boundary maximum-principle problem and is not yet available. If such a bracket were available and if the elementary global finite-difference comparison for eta were available, then
   X^eta(t-tau,y) <= X^gamma(t,y) <= X^eta(t+tau,y)
implies, for each h,
   X^gamma(y+h)-X^gamma(y) <= Lh + [X^eta(t+tau,y)-X^eta(t-tau,y)].
The bracket term has slope at most 2L by the same global argument at two times, giving |grad X^gamma|<=3L asymptotically. For the target, F002 could choose L=epsilon/3; for sharp C008 this loses the constant.

3. Planar perturbation sanity check. With eta=0 and gamma=alpha psi compact smooth, let U(t,z) solve the one-dimensional step problem and p=-U_z. The first variation v=partial_alpha u|0 solves v_t=Delta v+f'(U)v with initial data psi(y) times delta_0(z). Since p solves the same one-dimensional linear equation with the same initial delta and coefficients are independent of y, separation gives v=(S_t^y psi)(y) p(t,z). Consequently Y=partial_alpha X|0 = -v/U_z at z=X^0_lambda equals S_t^y psi(y), exactly and for all lambda. Hence the perturbative planar prediction is C008 with L=0 and no lambda-end danger; grad decays like the heat smoothing of bounded psi. This shows the most obvious lambda(t)->0 counterexample at first order is not valid.

4. Heat toy with moving x and lambda->0. For eta=0, gamma=A on a half-line and 0 on the other half-line, the pure heat solution separates into transverse Gaussian masses times vertical half-line tails. For z=zeta t with zeta bounded away from 0, a transverse point at distance y from the high side has high-side weight exp(-y^2/(4t)+zeta A/2) relative to the low-side weight. High side dominates only for y=O(sqrt(t)), and the level slope is O(t^{-1/2}); in the farther Gaussian tail z>>t the slope bound improves like t/z or sqrt(t)/z at the dominance edge. Thus this toy also supports rather than refutes C008. It does not satisfy the positive-front hypothesis and is not submitted as mathematics.

Potential next theorem, if pursued later: prove a special-case gradient-smoothing estimate for the vertical-displacement quotient Y=partial_s X^{eta+s a}. It is tempting to view Y(0,y)=a(y) bounded and hope for grad Y->0. The quotient equation has no zeroth-order term but a drift 2 grad log p; F007 rules out general C0-to-Linf decay and F008 shows smoothing the characteristic initial datum does not give the stronger C0 boundary premise. Any C008 proof along this line must therefore use the PDE front geometry and controlled behavior of the drift, not an abstract Markov semigroup theorem.
<!-- hyra:end-body -->
