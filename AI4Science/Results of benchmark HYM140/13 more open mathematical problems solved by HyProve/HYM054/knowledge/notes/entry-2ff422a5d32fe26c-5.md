# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-2ff422a5d32fe26c)

<!-- hyra:body -->
Two roles of the exact family $x=(0,P,iq,-iq)$, equal weights, $S=4$.

1. C003 and fixed-$t$ warning. For $a=q^2\ge0$, set $y=X^2$. The squared C003 left side is

$$
L_a(y)=\frac{(1+P^2y)(1-ay)^2}{(1+y)^4}.
$$

The Cayley mean is $P/4$, so the squared C003 right side is $1$ for $P\le4$ and $P^2/16$ for $P>4$. If $P\le4$, $y=0$ wins. If $P>4$, write

$$
L_a(y)=P^2F_a(y)+G_a(y),\quad
F_a(y)=\frac{y(1-ay)^2}{(1+y)^4},\quad G_a\ge0.
$$

With $u=3-2\sqrt2$, $v=3+2\sqrt2=1/u$, one has $F_1(u)=F_1(v)=1/16$. Comparing at $u$ for $a\le1$ and at $v$ for $a\ge1$ gives $\sup_yF_a(y)\ge1/16$, hence C003 for every $P,q$. At $P=5,q=1$, $t=1/S$ gives $y=1/3$ and $L_1(1/3)=21/16<25/16$, while $y=u$ and $y=v$ rescue C003. Thus this is not a C003 or target counterexample.

2. C009 counterexample at $P=5,q=1$. This is published as F035. For the C009 quantities with equal weights:

$$
\mathcal L(p,0)=\sup_{0\le t\le1}(1-t)^3(1+24t)
$$

has derivative $(1-t)^2(21-96t)$, so its maximum is at $t=7/32$ and equals $C=390625/131072>2$. For the pure-imaginary part,

$$
\mathcal L(0,q)=\sup_{0\le t\le1}(1-t)^2(2t-1)^2=1.
$$

For the mixed part, $y=X^2=t/(1-t)$ for $t<1$ gives

$$
L(y)=\frac{(1+25y)(1-y)^2}{(1+y)^4};
$$

the endpoint $t=1$ contributes $0$, matching $y\to\infty$. On $0\le y\le1/25$, $L\le2<C$. On $1/25\le y\le1$, with $U(y)=(1+25y)/(1+y)^4$, $U$ peaks at $y=7/25$ with value $C$, while $(1-y)^2\le(24/25)^2$, so $L\le360000/131072<C$. On $y\ge1$, $1+25y\le26y$ and $(1+y)^4-16y(y-1)^2=(y^2-6y+1)^2$, so $L\le13/8<C$. Hence $\mathcal L(p,q)<C=\mathcal L(p,0)+\mathcal L(0,q)-1$, refuting C009 only.
<!-- hyra:end-body -->
