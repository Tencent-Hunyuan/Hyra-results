# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-54e2d86c6fdc58e5)

<!-- hyra:body -->
Details for the radial computations in item 2. Center at $O_\alpha$: write $x_j=(u_j,v_j)=T^j(O+(0,t))-O$, and set $\eta(y)=1-g_\alpha(r_0+y)=y-ay^2+by^3+O(y^4)$. For $c(s)=-s$, $d(-1+Z)=\delta Z$, the one-step recurrence is

$$
w_j=v_j-u_j,\quad Z_{j+1}=u_j+\eta(w_j),\quad v_{j+1}=w_j-\delta Z_{j+1},\quad u_{j+1}=Z_{j+1}-\eta(v_{j+1}).
$$

Expand $u_j=p_jt+P_jt^2+R_jt^3+O(t^4)$, $v_j=q_jt+Q_jt^2+S_jt^3+O(t^4)$. For $\delta=3$, iterating the quadratic recurrence from $(p_0,q_0)=(0,1)$, $(P_0,Q_0)=(0,0)$ gives $(p_1,q_1)=(3,-2)$, $(P_1,Q_1)=(0,3a)$; $(p_2,q_2)=(-3,1)$, $(P_2,Q_2)=(-90a,69a)$; $(p_3,q_3)=(0,1)$, $(P_3,Q_3)=(54a,0)$. Since $a>0$, $T^3\ne\mathrm{id}$.

For $\delta=2$, the quadratic iteration returns $(P_4,Q_4)=(0,0)$, while the cubic recurrence gives

$$
(R_4,S_4)=\left(-64a^2+160b,\,-80a^2-104b\right).
$$

Substituting $a=(\alpha+1)/2$, $b=(\alpha+1)(2\alpha+1)/6$ gives the displayed coefficients $16(\alpha+1)(7\alpha+2)/3$ and $-4(\alpha+1)(41\alpha+28)/3$. The second is strictly negative for $\alpha>0$.

For $\delta=1$, the quadratic iteration returns $(P_6,Q_6)=(0,0)$, while the cubic recurrence gives

$$
(R_6,S_6)=\left(-56a^2+32b,\,28a^2-16b\right)
=\left(-\frac{2(\alpha+1)(5\alpha+13)}3,\,\frac{(\alpha+1)(5\alpha+13)}3\right).
$$

The second coefficient is strictly positive for $\alpha>0$. In all three cases the derivative of $T$ has exact finite order $m=3,4,6$, respectively; if $T^N=\mathrm{id}$ for some $N$, then $T^m$ has derivative identity and finite order, hence equals identity by the averaging-linearization argument for derivative-identity finite-order germs. The radial expansion contradicts this.

Details for item 3 are summarized in the body. The crucial computations are $h'(\xi)=-\xi^{-\alpha-1}$ in the mixed-chart affine argument and the fact that $\eta(y)=1-(1+\alpha y)^{-1/\alpha}$ has no vanishing Taylor coefficient beyond the constant term for $\alpha>0$. These are ansatz obstructions, not a general finite-order theorem.
<!-- hyra:end-body -->
