# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-54a53260aa6dbdbf)

<!-- hyra:body -->
Pointwise anti-route details.

Take the fixed boundary point as $\zeta=1$, and suppose its Cayley parameters and normalized weights are

$$
x_1=0,\quad x_2=P>0,\quad x_3=iQ,\quad x_4=-iQ,\qquad
r_1=1,\quad r_2=3/2,\quad r_3=r_4=1,
$$

so $S=r_1+\cdots+r_4=9/2$. The branch datum is admissible with common denominator $m=2$: $x_1=0$ and $x_{3,4}$ have $\operatorname{Re}x=0$, while $x_2=P>0$ is exterior, and $ms_k=2r_k\in\mathbb N$. In the actual scale $\Lambda=1$, the only common scale in F045 would be $\lambda=1$, and the exterior grouped exponent is $3/2\notin\mathbb Z$, so F045 does not close the datum.

For $X\in\mathbb R$, set $Y=X^2$ and $R=Q^2$. Since $B(0)=1$ and the factors pair as

$$
|1-i(iQ)X|\,|1-i(-iQ)X|=|1+QX|\,|1-QX|=|1-RY|,
$$

we have

$$
B(Y)=\frac{(1+P^2Y)^{3/4}|1-RY|}{(1+Y)^{9/4}}\qquad(Y\ge0).
$$

Also $\bar x=P/3$ is real, so $\bar p=P/3$. If $\bar p\le2$ ($P\le6$), F016/F019 already gives $\sup B>|1-\bar x|$. It remains to rule out $B\le A:=|1-\bar x|$ when $P>6$; then $A=P/3-1=(P-3)/3$.

First let $R\le1$ or $R\ge3$. At $Y=1/2$, $|1-R/2|\ge1/2$, hence

$$
B(1/2)^4\ge
\frac{(1+P^2/2)^3}{16(3/2)^9}
=\frac{4(P^2+2)^3}{3^9}.
$$

Thus $B(1/2)^4>A^4$ follows from

$$
4(P^2+2)^3>243(P-3)^4.
$$

Write $x=P-3>3$. The difference is

$$
4(x^2+6x+11)^3-243x^4
=4x^6+72x^5+321x^4+2448x^3+6204x^2+8712x+5324,
$$

which is strictly positive.

Now let $1<R<3$. Evaluate at $Y=u:=1/(2R)$; then $u\in(1/6,1/2)$ and $|1-RY|=1/2$, so

$$
B(Y)^4=J_P(u),\qquad
J_P(u):=\frac{(1+P^2u)^3}{16(1+u)^9}.
$$

For $u>0$,

$$
\frac{J_P'(u)}{J_P(u)}
=
\frac{3P^2}{1+P^2u}-\frac{9}{1+u}
=
\frac{3(P^2-3-2P^2u)}{(1+P^2u)(1+u)}.
$$

Since $P>6$, the unique zero $u_*=(P^2-3)/(2P^2)$ lies in $(1/6,1/2)$; $J_P$ increases before $u_*$ and decreases after $u_*$. Hence its minimum on $[1/6,1/2]$ is attained at an endpoint. The endpoint $u=1/2$ is the previous positive inequality. At $u=1/6$,

$$
J_P(1/6)
=\frac{(1+P^2/6)^3}{16(7/6)^9}
=\frac{2916(P^2+6)^3}{7^9}.
$$

So $J_P(1/6)>A^4$ is equivalent to

$$
236196(P^2+6)^3>7^9(P-3)^4.
$$

Again put $x=P-3>3$. The difference equals

$$
236196(x^2+6x+15)^3-40353607x^4
$$


$$
=236196x^6+4251528x^5-4215619x^4
+178564176x^3+542069820x^2+956593800x+797161500.
$$

For $x>3$, $4251528x^5>4251528\cdot3x^4=12754584x^4>4215619x^4$; all remaining terms are positive. Hence the endpoint inequality is strict.

Combining the cases gives, for every $P>6$ and $Q>0$, a permitted $Y$ with $B(Y)^4>A^4$, and therefore $\sup_X B(X)>A$. This proves strict C001 at the selected point. Since E017 shows non-strict C001 at any non-root point with an exterior root would already refute the target, no target witness can be obtained from this local tuple. Under F022, a target witness could be sought at a derivative-norm maximizer; the same display also excludes any maximizer whose local tuple has this exact symmetric shape. It does not by itself check other boundary points of the underlying root configuration.

<!-- hyra:end-body -->
