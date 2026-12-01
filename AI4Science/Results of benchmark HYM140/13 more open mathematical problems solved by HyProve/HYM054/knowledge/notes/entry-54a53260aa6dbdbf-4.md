# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-54a53260aa6dbdbf)

<!-- hyra:body -->
# Research note — NOT A FACT

This note replaces the previous P039 attachment. Work at a selected non-root boundary point rotated to $\zeta=1$. Use the parametrization $\mu=-iX/(1-iX)$, $Y=X^2$, so

$$
|1+\mu(x-1)|=\frac{|1-ixX|}{\sqrt{1+X^2}}.
$$

Consider normalized weights

$$
r=(1,3/2,1,1)
$$

and Cayley data

$$
x=(0,P,iQ,-iQ),\qquad P>0,\ P\ne1,\ Q\ge0.
$$

Put $u=Q^2$. Then

$$
B_r=\sup_{Y\ge0}B_u(Y),\qquad
B_u(Y)=\frac{|1-uY|(1+P^2Y)^{3/4}}{(1+Y)^{9/4}},
$$

because the $x=0$ factor contributes $(1+Y)^{-1/2}$, the $\pm iQ$ factors contribute $|1-uY|/(1+Y)$, and the exterior factor contributes $((1+P^2Y)/(1+Y))^{3/4}$. Also

$$
\bar x=\frac{(3/2)P}{1+3/2+1+1}=\frac P3.
$$

Hence

$$
H:=H(\bar x)=\begin{cases}1,&P\le3,\\ P/3,&P>3,\end{cases}
\qquad
A:=|1-\bar x|<H
$$

for every $P>0$. It suffices to prove $B_r\ge H$: for an actual common scale $s=\Lambda r$ with $\Lambda\ge1$, $B_s=B_r^\Lambda\ge H$ because $H\ge1$. This excludes both $B_s\le A$ and $A<B_s<H$.

If $P\le3$, then $B_r\ge B_u(0)=1=H$. It remains to exclude $B_r<H$ when $P>3$.

For $u=0$ write $B_0(Y)=(1+P^2Y)^{3/4}/(1+Y)^{9/4}$. Choose

$$
Y_1=\frac1{10},\qquad Y_2=2,
$$

and define $R_j=H/B_0(Y_j)$.

At $Y_1$,

$$
R_1^4
=
\frac{H^4}{B_0(Y_1)^4}
=
\frac{P^4}{81}\frac{(11/10)^9}{(1+P^2/10)^3}.
$$

Let $z=P^2/10>0$. Then $P^4=100z^2$, so

$$
R_1^4
=
\frac{11^9}{81\cdot10^7}\frac{z^2}{(1+z)^3}.
$$

The elementary maximum $z^2/(1+z)^3\le4/27$ holds for $z>0$ (differentiate, or use $(z-2)^2\ge0$ after rearrangement). Therefore

$$
R_1^4\le\frac{4\cdot11^9}{2187\cdot10^7}.
$$

This is strictly less than $(5/6)^4=625/1296$: equivalently

$$
4\cdot1296\cdot11^9
<
625\cdot2187\cdot10^7,
$$

an integer comparison $12\,223\,595\,646\,144<13\,668\,750\,000\,000$. Hence $R_1<5/6$.

At $Y_2$,

$$
R_2^4
=
\frac{P^4}{81}\frac{3^9}{(1+2P^2)^3}
=
\frac{3^5(P^2)^2}{(1+2P^2)^3}.
$$

The function $z^2/(1+2z)^3$ decreases for $z>1$, because its logarithmic derivative is $2/z-6/(1+2z)=2(1-z)/(z(1+2z))$. Since $P>3$, $z=P^2>9$, so

$$
R_2^4<\frac{3^5\cdot9^2}{19^3}=\frac{3^9}{19^3}<16,
$$

because $3^9=19683<109744=16\cdot19^3$. Hence $R_2<2$.

Now suppose $B_r<H$. At $Y_1$,

$$
|1-u/10|\,B_0(Y_1)=B_u(Y_1)<H,
$$

so $|1-u/10|<R_1<1$, and in particular

$$
u>10(1-R_1).
$$

At $Y_2$,

$$
|1-2u|\,B_0(Y_2)=B_u(Y_2)<H,
$$

so $|1-2u|<R_2$, and in particular

$$
u<\frac{1+R_2}{2}.
$$

But $R_1<5/6$ and $R_2<2$ give

$$
20R_1+R_2<\frac{50}{3}+2=\frac{56}{3}<19.
$$

Rearranging $20R_1+R_2<19$ yields

$$
10(1-R_1)>\frac{1+R_2}{2},
$$

contradicting the two displayed bounds on $u$. Thus $B_r\ge H$ for $P>3$, completing the selected-point exclusion.

The scope is local: the argument excludes every potential derivative-maximizing non-root point whose Cayley data have this shape after rotation. It does not check the other boundary points of the same fixed root configuration, and it is not a proof of RNC003 or of the full theorem.
<!-- hyra:end-body -->
