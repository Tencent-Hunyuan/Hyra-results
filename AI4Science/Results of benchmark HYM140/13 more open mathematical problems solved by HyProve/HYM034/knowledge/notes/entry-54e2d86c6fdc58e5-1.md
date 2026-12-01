# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-54e2d86c6fdc58e5)

<!-- hyra:body -->
Detailed coefficient check for the normalized affine obstruction. Use centered variables $u=s$, $v=r-1/\alpha$, and write $c(u)=\kappa u+c_2u^2+O(u^3)$, $d(-1+Z)=\delta Z+d_2Z^2+O(Z^3)$. Let $A=(\alpha+1)/2$ be the coefficient of $v^2$ in $g_\alpha(1/\alpha+v)=(1+\alpha v)^{-1/\alpha}=1-v+Av^2+O(v^3)$. If $w=v+c(u)$, then

$$
Z:=z+1=u+w-Aw^2+O(3),\quad
v_T=w-\delta Z-d_2Z^2+O(3).
$$

The quadratic part of $v_T$ is

$$
\bigl(c_2(1-\delta)+\delta A\kappa^2-d_2(1+\kappa)^2\bigr)u^2
+2\bigl(\delta A\kappa-d_2(1+\kappa)\bigr)uv
+\bigl(\delta A-d_2\bigr)v^2.
$$

If $T$ is affine, the last two displayed $v^2$ and $uv$ coefficients must vanish. Thus $d_2=\delta A$ and $d_2(1+\kappa)=\delta A\kappa$. Subtracting gives $\delta A=0$. Since $A>0$, $\delta=0$. The linear part is then $\begin{pmatrix}1&0\\\kappa&1\end{pmatrix}$ in normalized centered coordinates: if $\kappa\ne0$, no positive power is the identity; if $\kappa=0$, an affine $T$ fixing $O_\alpha$ is the identity, and $H^{-1}V=\mathrm{id}$ on a neighbourhood forces $V=H$. In the displayed shear forms, $V=H$ forces $d=0$ by comparing the $s$-coordinate with injectivity of $g_\alpha$, then $c=0$. Hence the exact-affine normalized subansatz cannot give a nontrivial finite-order $T$ with distinct $K,L$.

For the commuting-flow calculation, put $C(s)=\int_0^s c(\sigma)\,d\sigma$ and $D(z)=\int_{-1}^z d(\zeta)\,d\zeta$. With symplectic form $ds\wedge dr$, $V$ is the time-one map of $C(s)$, while $H$ is the time-one map of $D(z)$ because $z=s-g_\alpha(r)$ is constant along that flow. Their Poisson bracket is

$$
\{C(s),D(s-g_\alpha(r))\}
=C'(s)D'(z)\partial_r(s-g_\alpha(r))
=-c(s)d(z)g_\alpha'(r),
$$

and $g_\alpha'(r)=-(\alpha r)^{-1/\alpha-1}\ne0$. Since $(s,z)$ are local coordinates near $O_\alpha$, simultaneous noncommuting flows are impossible unless $c\equiv0$ or $d\equiv0$. This rules out only the common-flow commutativity mechanism, not finite-order products.
<!-- hyra:end-body -->
