# HYM016 · Sum of medians times sum of cubed internal angle bisectors

*HY4*

## Problem

Let $ABC$ be an acute Euclidean triangle with side lengths $a,b,c$ opposite $A,B,C$, respectively, and semiperimeter $s=(a+b+c)/2$. Let $m_a,m_b,m_c$ be the lengths of the medians from the corresponding vertices, and let $w_a,w_b,w_c$ be the lengths of the internal angle-bisector segments from each vertex to the opposite side.

Prove or disprove that every such acute triangle satisfies

$$
(m_a+m_b+m_c)(w_a^3+w_b^3+w_c^3)\ge s^4.
$$

## Solution

The assertion is **true**, with equality exactly for the equilateral triangle.

### 1. Formulas and normalization

We use the standard median and internal-bisector formulas

$$
m_a^2=\frac{2b^2+2c^2-a^2}{4},\qquad
w_a^2=bc\left(1-\frac{a^2}{(b+c)^2}\right),
$$

and their cyclic analogues. In Ravi variables

$$
x=s-a,\quad y=s-b,\quad z=s-c>0
$$

these become

$$
m_a^2=sx+\frac{(y-z)^2}{4},\qquad
w_a^2=\frac{4sx\,(x+y)(x+z)}{(s+x)^2}.
$$

These Ravi-variable forms are also recorded, for example, in W.-D. Jiang and M. Bencze, *Some geometric inequalities involving angle bisectors and medians of a triangle*, J. Math. Inequal. **5** (2011), 363–369, Lemma 2.1 (DOI `10.7153/jmi-05-32`). We have verified them directly from the displayed standard formulas.

Both sides of the desired inequality are homogeneous of degree $4$. Hence we may set

$$
s=1,\qquad x+y+z=1.
$$

Then

$$
a=y+z,\quad b=z+x,\quad c=x+y,
$$

and

$$
m_a^2=x+\frac{(y-z)^2}{4},\qquad
w_a^2=\frac{4x(x+y)(x+z)}{(1+x)^2}
      =\frac{4x(x+yz)}{(1+x)^2}.
\tag{1}
$$

Also

$$
b^2+c^2-a^2=2(x-yz),
\tag{2}
$$

and cyclically. Thus the triangle is acute iff

$$
x>yz,\quad y>xz,\quad z>xy.
\tag{3}
$$

Because the assertion is symmetric, assume

$$
0<x\le y\le z.
$$

Then $x\le 1/3$, and the last two inequalities in (3) are automatic: for example $xz<x\le y$. Hence acuteness is equivalent here to

$$
t:=yz<x.
\tag{4}
$$

Write

$$
M=\sum m_a,\qquad W=\sum w_a^3,\qquad F=MW.
$$

We prove $F\ge1$.

For later use note the following elementary fact. If

$$
P(x)=\sum_{j=0}^d p_jx^j
$$

and $0\le x\le1/3$, put $u=3x$. The Bernstein coefficients on $[0,1/3]$ are

$$
\beta_i=\sum_{j=0}^i \frac{\binom ij}{\binom dj}\frac{p_j}{3^j}
\quad (0\le i\le d),
\tag{5}
$$

so that

$$
P(x)=\sum_{i=0}^d \beta_i\binom di u^i(1-u)^{d-i}.
$$

Since every basis function is nonnegative on $0\le u\le1$, all $\beta_i\ge0$ imply $P\ge0$. We shall use this only with the explicit exact lower bounds displayed below; the conversion formula makes each check a finite exact-rational calculation.

### 2. Smoothing in the product $t=yz$

Fix $x\in(0,1/3]$, let $S=1-x$, and let $y,z$ be the ordered roots of

$$
Y^2-SY+t=0.
$$

Thus $y+z=S,\ yz=t$, and $y\le z$. The ordering $y\ge x$ gives

$$
t\ge x(1-2x),
$$

while $t\le S^2/4$. Together with (4),

$$
x(1-2x)\le t<\min\left\{x,\frac{(1-x)^2}{4}\right\}.
\tag{6}
$$

Let

$$
\alpha=3-2\sqrt2,
$$

the positive root of $x=(1-x)^2/4$ smaller than $1$. Thus the upper endpoint in (6) is $x$ for $0<x\le\alpha$, and $(1-x)^2/4$ for $\alpha\le x\le1/3$.

We claim that, for fixed $x$, both $M$ and $W$ are decreasing functions of $t$.

#### 2.1 Median sum

Assume $y<z$, and set $D=z-y>0$. Then

$$
\frac{dy}{dt}=\frac1D,\qquad \frac{dz}{dt}=-\frac1D.
$$

From (1),

$$
m_a=\frac12\sqrt{A},\qquad A=(1+x)^2-4t,
$$

so

$$
\frac{dm_a}{dt}=-\frac1{\sqrt A}.
\tag{7}
$$

For $u=y,z$, using $z$ or $y$ equal to $S-u$,

$$
m_u=\frac12\sqrt{C(u)},\quad
C(u)=(1+u)^2-4x(S-u)
=u^2+(2+4x)u+(1-2x)^2.
$$

Let

$$
H(u)=\frac{1+2x+u}{\sqrt{C(u)}}.
$$

Since $C'(u)=2(1+2x+u)$,

$$
H'(u)=\frac{C(u)-(1+2x+u)^2}{C(u)^{3/2}}
      =-\frac{8x}{C(u)^{3/2}}<0.
\tag{8}
$$

Consequently

$$
\frac{d(m_b+m_c)}{dt}
=\frac{H(y)-H(z)}{2D}
=\frac1{2D}\int_y^z\frac{8x}{C(u)^{3/2}}\,du .
\tag{9}
$$

Now $C'(u)>0$, so for $u\in[y,z]$,

$$
C(u)\ge C(y).
$$

Moreover

$$
C(y)-A=(y-x)(2+x+y+4z)\ge0.
\tag{10}
$$

Thus $C(u)\ge A$ on $[y,z]$, and (9) gives

$$
\frac{d(m_b+m_c)}{dt}\le \frac{4x}{A^{3/2}}.
\tag{11}
$$

Combining (7) and (11),

$$
\frac{dM}{dt}\le \frac{4x-A}{A^{3/2}}.
\tag{12}
$$

From (6), $A\ge4x$: if $x\le\alpha$, then $t<x$ and $(1-x)^2\ge4x$, so

$$
A>(1+x)^2-4x=(1-x)^2\ge4x;
$$

if $x\ge\alpha$, then $t\le(1-x)^2/4$, so

$$
A\ge(1+x)^2-(1-x)^2=4x.
$$

Hence $dM/dt\le0$, strictly when $y<z$ and we are in the open acute region.

#### 2.2 Bisector-cube sum

From (1),

$$
w_a^3=\left(\frac{2\sqrt{x(x+t)}}{1+x}\right)^3,
$$

so

$$
\frac{d}{dt}w_a^3
=\frac{12x\sqrt{x(x+t)}}{(1+x)^3}.
\tag{13}
$$

For $u=y,z$, since $S=1-x$,

$$
w_u^2=\frac{4S\,u(x+u)}{(1+u)^2},\qquad
w_u^3=\phi(u):=\left(\frac{2\sqrt S\,\sqrt{u(x+u)}}{1+u}\right)^3.
$$

A direct differentiation gives

$$
\phi'(u)=12S^{3/2}B(u),
\quad
B(u)=\frac{\sqrt{u(x+u)}\,[x+(2-x)u]}{(1+u)^4}.
\tag{14}
$$

Differentiating once more,

$$
B'(u)=\frac{R_x(u)}{2\sqrt u\,(1+u)^5\sqrt{x+u}},
\tag{15}
$$

where

$$
R_x(u)=4xu^3-8u^3+5x^2u^2-20xu^2+8u^2-10x^2u+8xu+x^2.
\tag{16}
$$

We need the following lemma.

**Lemma.** For $0<x\le1/3$ and $x\le u\le U:=1-2x$,

$$
B'(u)\ge K_x:=\frac{\sqrt2\,x^2}{(1-x)^{3/2}(1+x)^3}.
\tag{17}
$$

*Proof of the lemma.* Put

$$
\lambda=x+\frac9{16}(U-x)=\frac{9-11x}{16},
$$

so $x\le\lambda\le U$.

First,

$$
R_x(x+v)-R_x(x)=vH_x(v),
$$

where

$$
H_x(v)=(4x-8)v^2+(17x^2-44x+8)v+2x(11x^2-37x+12).
$$

For $0\le x\le1/3$, the coefficient $4x-8$ is negative, so $H_x$ is concave in $v$. Also

$$
H_x(0)=2x(11x^2-37x+12)>0
$$

because the smaller root of $11x^2-37x+12$ is $4/11>1/3$, and

$$
H_x(1-3x)=x(7x^2-21x+8)>0
$$

because $7x^2-21x+8>0$ on $[0,1/3]$. Hence $H_x(v)\ge0$ for $0\le v\le1-3x$, and therefore

$$
R_x(u)\ge R_x(x)\qquad (x\le u\le U).
\tag{18}
$$

Also $R'_x(x)=H_x(0)>0$, and $R_x'$ is a quadratic with negative leading coefficient. Thus $R_x$ has no interior local minimum on $[x,U]$ (it increases and then possibly decreases). Hence, on $[\lambda,U]$,

$$
R_x(u)\ge \min\{R_x(\lambda),R_x(U)\}.
\tag{19}
$$

The denominator in (15) is increasing in $u$. Thus

$$
B'(u)\ge \frac{R_x(x)}{\Delta_x(\lambda)}\quad(x\le u\le\lambda),
$$

and

$$
B'(u)\ge
\frac{\min\{R_x(\lambda),R_x(U)\}}{\Delta_x(U)}
\quad(\lambda\le u\le U),
$$

where

$$
\Delta_x(u)=2\sqrt u\,(1+u)^5\sqrt{x+u}.
$$

It remains to check the three inequalities

$$
\frac{R_x(x)}{\Delta_x(\lambda)}\ge K_x,\quad
\frac{R_x(\lambda)}{\Delta_x(U)}\ge K_x,\quad
\frac{R_x(U)}{\Delta_x(U)}\ge K_x.
\tag{20}
$$

All quantities are positive. Write $C=9x^2-38x+17$, so $R_x(x)=x^2C$. After squaring, the three inequalities are respectively $E_1\ge0,E_2\ge0,E_3\ge0$, where

$$
E_1=C^2(1-x)^3(1+x)^6
-8\lambda(1+\lambda)^{10}(x+\lambda),
$$

$$
E_2=R_x(\lambda)^2(1+x)^6
-8192x^4(1-x)^8(1-2x),
$$

$$
E_3=R_x(U)^2(1+x)^6
-8192x^4(1-x)^8(1-2x).
$$

We verify these on $0\le x\le1/3$ by Bernstein expansion using (5). Exact arithmetic gives the following **lower bounds** for the Bernstein coefficients of $E_1$, $100E_2$, and $100E_3$ (for $E_3$, the first two exact coefficients are $0$):

$$
\begin{array}{c|l}
E_1&69,87,98,103,103,100,92,82,71,59,47,35,24,15\\
100E_2&122,129,135,141,137,119,91,61,33,15,7,10,22,41,65\\
100E_3&0,0,7,22,33,35,29,21,15,14,19,28,41,54,65
\end{array}
$$

All entries are nonnegative. Hence $E_1,E_2,E_3\ge0$, proving (20) and the lemma. $\square$

Now return to $W$. Since $dy/dt=1/D,\ dz/dt=-1/D$,

$$
\frac{d}{dt}\bigl(\phi(y)+\phi(z)\bigr)
=\frac{\phi'(y)-\phi'(z)}D
=-\frac{12S^{3/2}}D\int_y^z B'(u)\,du .
$$

By the lemma and (4),

$$
\frac{dW}{dt}
\le
\frac{12x\sqrt{x(x+t)}}{(1+x)^3}
-12S^{3/2}K_x
=
\frac{12}{(1+x)^3}\left(x\sqrt{x(x+t)}-\sqrt2\,x^2\right).
$$

Since $t<x$,

$$
x\sqrt{x(x+t)}<\sqrt2\,x^2.
$$

Therefore

$$
\frac{dW}{dt}<0.
\tag{21}
$$

Combining the two smoothing results, $F=MW$ is decreasing in $t$.

### 3. The right boundary $yz=x$

By (6), for $0<x\le\alpha$ the infimum as $t$ increases is attained on the closure $t=x$. It suffices to prove $F>1$ there.

Set

$$
r=\sqrt2,\qquad \tau=r-1.
$$

On $yz=x$ and $x+y+z=1$,

$$
(1+y)(1+z)=2.
$$

Put $\xi=y$. Then $0<\xi\le\tau$ and

$$
z=\frac{1-\xi}{1+\xi},\qquad
x=\frac{\xi(1-\xi)}{1+\xi}.
\tag{22}
$$

Indeed $y\le z$ is equivalent to $\xi\le\tau$, and

$$
x'(\xi)=\frac{1-2\xi-\xi^2}{(1+\xi)^2}\ge0,\qquad x(\tau)=\tau^2=\alpha.
$$

The triangle is right-angled at $A$; its side lengths are

$$
h=y+z=\frac{1+\xi^2}{1+\xi},\quad
B=x+z=1-\xi,\quad
C=x+y=\frac{2\xi}{1+\xi},
$$

with $h$ the hypotenuse.

#### 3.1 Median sum on the right boundary

For a right triangle,

$$
m_x=\frac h2,\quad
m_y=\frac12\sqrt{B^2+4C^2},\quad
m_z=\frac12\sqrt{C^2+4B^2}.
$$

Also $B^2+C^2=h^2$ and $BC=2x=2(1-h)$. Hence

$$
M=\frac12\left[h+\sqrt{5h^2+4\sqrt{h^4+9(1-h)^2}}\right].
\tag{23}
$$

Here $h\in[2\tau,1]$, and $2\tau>4/5$.

Let

$$
N_0=N_0(h)=h^4+9(1-h)^2,\quad S_0=\sqrt{N_0},\quad
U_0=5h^2+4S_0 .
$$

Then the inner radical in (23) is $\sqrt{U_0}$. Now

$$
N_0'=4h^3+18h-18,\qquad N_0''=12h^2+18>0.
$$

Thus $N_0'\ge N_0'(4/5)=-194/125$. Also $S_0\ge h^2\ge16/25$. If $N_0'<0$, then

$$
\frac{N_0'}{S_0}\ge
\frac{-194/125}{16/25}=-\frac{97}{40};
$$

if $N_0'\ge0$, this quotient is nonnegative. Therefore

$$
U_0'=10h+\frac{2N_0'}{S_0}
\ge 10\cdot\frac45-\frac{97}{20}
=\frac{63}{20}>0.
$$

So the right side of (23) is increasing in $h$. Since

$$
h'(\xi)=-\frac{1-2\xi-\xi^2}{(1+\xi)^2}\le0,
$$

$M(\xi)$ is decreasing on $0<\xi\le\tau$. At $\xi=\tau$ the triangle is isosceles right with legs $1-\tau$, so

$$
M(\xi)\ge M_0:=\tau+\sqrt5\,(1-\tau).
\tag{24}
$$

#### 3.2 Bisector-cube sum on the right boundary

With

$$
D=1+2\xi-\xi^2,\qquad \rho=\sqrt{1+\xi^2},
$$

substitution of (22) into (1) gives

$$
w_x=\frac{2\sqrt2\,\xi(1-\xi)}D,\quad
w_y=\frac{2\sqrt2\,\xi\rho}{(1+\xi)^2},\quad
w_z=(1-\xi)\rho.
\tag{25}
$$

Let $W=\sum w^3$. Put

$$
H=1-\xi+2\xi^2,\qquad J=1-2\xi-\xi^2.
$$

Direct differentiation of (25) gives the identity

$$
-\frac{W'}{3H\rho(1-\xi)^2}
=
1-\mathcal R-\mathcal S,
\tag{26}
$$

where

$$
\mathcal R=\frac{16r\xi^2}{(1+\xi)^7(1-\xi)^2},\qquad
\mathcal S=\frac{16r\xi^2J}{D^4H\rho}.
$$

For $0<\xi<\tau$, $J>0$. Since $\rho\ge1$, it is enough to prove

$$
\mathcal R+\mathcal S_0\le1,\qquad
\mathcal S_0:=\frac{16r\xi^2J}{D^4H}.
\tag{27}
$$

Let

$$
A=16r\xi^2,\qquad E=(1+\xi)^7(1-\xi)^2.
$$

Using $\tau^2+2\tau=1$,

$$
J=(\tau-\xi)(\xi+\tau+2),
\tag{28}
$$

and

$$
E-A=(\tau-\xi)Q(\xi),
\tag{29}
$$

where

$$
\begin{aligned}
Q(\xi)={}&1+r+(8+7r)\xi+(7r-2)\xi^2+(12+5r)\xi^3+(8+3r)\xi^4\\
&-3r\xi^5-(6+3r)\xi^6-(4+r)\xi^7-\xi^8 .
\end{aligned}
$$

Since $0\le\xi\le\tau<1/2$,

$$
\begin{aligned}
Q(\xi)-\{1+r+(8+7r)\xi\}
\ge{}&(7r-2)\xi^2+(12+5r)\xi^3\\
&+\left(8+3r-\frac{3r}{2}-\frac{6+3r}{4}-\frac{4+r}{8}-\frac1{16}\right)\xi^4\\
={}&(7r-2)\xi^2+(12+5r)\xi^3+
\left(\frac{95}{16}+\frac{5r}{8}\right)\xi^4>0.
\end{aligned}
$$

Thus $Q\ge Q_0:=1+r+(8+7r)\xi$. Because $\xi<\tau$, (28)–(29) show that (27) follows from

$$
P(\xi):=Q_0D^4H-A(\xi+\tau+2)E\ge0.
\tag{30}
$$

Expansion gives

$$
\begin{aligned}
P={}&1+r+(15+14r)\xi+(38+47r)\xi^2-(44-6r)\xi^3\\
&-(218+174r)\xi^4+(82-52r)\xi^5+(696+438r)\xi^6\\
&+(212+236r)\xi^7-(303+35r)\xi^8+(119+198r)\xi^9\\
&-(294+325r)\xi^{10}-(16+82r)\xi^{11}-16r\xi^{12}.
\end{aligned}
\tag{31}
$$

Now $\xi\le\tau<5/12$ and $\xi^2\le\tau^2<7/40$. Pairing the negative terms of degrees $10,11,12$ with $\xi^9$, the term of degree $8$ with $\xi^7$, the term of degree $4$ with $\xi^2$, and the term of degree $3$ with $\xi$, we get

$$
\begin{aligned}
P\ge{}&
\left(\frac{10193r}{216}-\frac{113}{18}\right)\xi^9
+\left(\frac{343}{4}+\frac{2657r}{12}\right)\xi^7\\
&+(696+438r)\xi^6+(82-52r)\xi^5
+\left(\frac{331r}{20}-\frac3{20}\right)\xi^2\\
&+\left(\frac{73}{10}+\frac{301r}{20}\right)\xi+(1+r)>0.
\end{aligned}
\tag{32}
$$

All coefficients on the right are positive; for instance $82-52r>0$ follows by squaring $82>52\sqrt2$. Hence $P>0$, so $W'<0$. Therefore

$$
W(\xi)\ge W(\tau).
\tag{33}
$$

At $\xi=\tau$, $x=\tau^2$ and $y=z=\tau$. Thus

$$
w_x=\tau,\qquad w_y=w_z=2\tau\sqrt{1-\tau},
$$

and, since $\tau^3=5r-7$,

$$
W(\xi)\ge W_0:=(5r-7)\bigl[1+16(1-\tau)^{3/2}\bigr].
\tag{34}
$$

#### 3.3 Endpoint estimate

The elementary rational bounds

$$
r>1.41421,\quad r<1.41422,\quad
\sqrt5>2.23605,\quad \sqrt{2-r}>0.76535
$$

are checked by squaring. Since $\tau=r-1$, they give

$$
\tau>0.41421,\qquad 1-\tau>0.58578,\qquad \tau^3=5r-7>0.07105 .
$$

From (24),

$$
M_0>0.41421+2.23605\cdot0.58578>\frac{431}{250}.
$$

From (34),

$$
W_0>0.07105\bigl[1+16\cdot0.58578\cdot0.76535\bigr]
>\frac{5801}{10000}.
$$

Therefore

$$
F(\xi)\ge M_0W_0>
\frac{431}{250}\cdot\frac{5801}{10000}
=\frac{2500231}{2500000}>1.
\tag{35}
$$

So the right boundary is strictly above $1$.

### 4. The isosceles boundary $y=z$

By (6), for $\alpha\le x\le1/3$ the maximal $t$ is $(1-x)^2/4$. By smoothing it is enough to treat

$$
y=z=\frac{1-x}{2}.
$$

Set

$$
u=\sqrt x.
$$

Then $u\in[\sqrt2-1,1/\sqrt3]$. On this boundary, (1) gives

$$
m_a=w_a=u,
$$

$$
m_b=m_c=\frac14\sqrt{9x^2-14x+9},
\qquad
w_b=w_c=\frac{2(1-x)\sqrt{1+x}}{3-x}.
$$

Hence

$$
M=u+\frac12\sqrt{9x^2-14x+9},
$$

and

$$
W=x^{3/2}+\frac{16(1-x)^3(1+x)^{3/2}}{(3-x)^3}.
\tag{36}
$$

We first use a lower Taylor bound. Let $f(v)=(1+v)^{3/2}$ and $c=1/3$. For $0\le x\le c$,

$$
f(x)=f(c)+f'(c)(x-c)+\int_x^c (v-x)f''(v)\,dv.
$$

Since $f''(v)=3/(4\sqrt{1+v})\ge f''(c)=3\sqrt3/8$, and since $3/16>1/6$,

$$
(1+x)^{3/2}
\ge f(c)+f'(c)(x-c)+\frac{\sqrt3}{6}(x-c)^2
=\frac{\sqrt3}{54}\bigl(9x^2+48x+31\bigr).
\tag{37}
$$

Equality holds at $x=1/3$.

Put

$$
p=9x^2+48x+31,\quad k=3-x,\quad q=9x^2-14x+9,
$$

and define

$$
\Phi=x^{3/2}+\frac{8\sqrt3}{27}\frac{(1-x)^3p}{k^3}.
$$

By (36)–(37), $W\ge\Phi$. We prove

$$
\left(u+\frac{\sqrt q}{2}\right)\Phi\ge1.
\tag{38}
$$

First,

$$
u\Phi=u^4+\frac{8\sqrt3}{27}u
\left(\frac{1-x}{3-x}\right)^3p.
$$

For $0\le x\le1/3$,

$$
\frac{1-x}{3-x}\le\frac13,\qquad p\le48,\qquad \sqrt3\,u\le1,
$$

so

$$
u\Phi\le \frac19+\frac{8}{27}\cdot\frac1{27}\cdot48
=\frac{155}{243}<1.
\tag{39}
$$

Thus

$$
V:=1-u\Phi>0.
$$

Also

$$
U:=\frac{\sqrt q\,\Phi}{2}>0.
$$

Inequality (38) is $U\ge V$. Since both sides are positive, it is equivalent to $U^2\ge V^2$. After multiplying by $4$, this is

$$
J:=(q-4x)\Phi^2+8u\Phi-4\ge0.
\tag{40}
$$

Write

$$
\Phi=\frac{C_0}{k^3},\qquad
C_0=u^3k^3+\frac{8\sqrt3}{27}(1-x)^3p.
$$

Then exact expansion gives the factorization

$$
81k^6J=(3u-\sqrt3)^2\,Q(u),
\tag{41}
$$

where

$$
\begin{aligned}
Q(u)={}&1728u^{22}+1584\sqrt3\,u^{21}+7281u^{20}
+582\sqrt3\,u^{19}-40899u^{18}\\
&-22804\sqrt3\,u^{17}-23675u^{16}
+46922\sqrt3\,u^{15}+345673u^{14}\\
&-52104\sqrt3\,u^{13}-635909u^{12}
+101738\sqrt3\,u^{11}+375283u^{10}\\
&-186700\sqrt3\,u^9+236155u^8
+162838\sqrt3\,u^7-463013u^6\\
&-44080\sqrt3\,u^5+199264u^4
-23632\sqrt3\,u^3+22252u^2\\
&+19112\sqrt3\,u-17228 .
\end{aligned}
\tag{42}
$$

It remains to prove $Q\ge0$ on

$$
u\in[\sqrt2-1,1/\sqrt3].
$$

Use Bernstein expansion on this interval. If $v=(u-(\sqrt2-1))/(1/\sqrt3-(\sqrt2-1))$, and $Q(u)=\sum A_jv^j$ in powers of $v$, the Bernstein coefficients are

$$
\beta_i=\sum_{j=0}^i
\frac{\binom ij}{\binom{22}{j}}A_j .
$$

Exact arithmetic gives the following integer lower bounds:

$$
\begin{aligned}
(\beta_0,\ldots,\beta_{22})>{ }&(718,1123,1529,1936,2344,2752,3160,3568,
3975,4380,4784,\\
&5186,5586,5982,6376,6765,7150,7531,7906,8276,8640,8998,9349).
\end{aligned}
$$

All are positive, hence $Q>0$ on the whole interval. From (41), $J\ge0$, with $J=0$ only at $u=1/\sqrt3$. Therefore (38) holds, and thus $F=MW\ge M\Phi\ge1$ on the isosceles boundary. Equality there occurs only when $x=1/3$, i.e. at the equilateral triangle.

### 5. Completion

Return to a general acute triangle. After ordering $x\le y\le z$ and fixing $x$, the parameter $t=yz$ lies in (6). By Sections 2.1 and 2.2, $F=MW$ decreases as $t$ increases.

- If $0<x\le\alpha$, then $t<x$; the decreasing function $F$ is bounded below by its limit on $t=x$, and Section 3 shows that this boundary value is $>1$.
- If $\alpha\le x\le1/3$, then $t\le(1-x)^2/4$; the decreasing function $F$ is bounded below by the isosceles boundary $y=z$, and Section 4 shows that this boundary value is $\ge1$, with equality only at $x=1/3$.

Thus $F\ge1$ for every acute triangle after normalization $s=1$. Undoing the normalization yields

$$
(m_a+m_b+m_c)(w_a^3+w_b^3+w_c^3)\ge s^4.
$$

At an equilateral triangle, $m_a=w_a=\sqrt3\,s/3$, so

$$
(m_a+m_b+m_c)=\sqrt3\,s,\qquad
w_a^3+w_b^3+w_c^3=\frac{s^3}{\sqrt3},
$$

and equality holds. The boundary analyses show that no other acute triangle gives equality. Hence the proposed inequality is true, sharp, with equality exactly in the equilateral case.

## Source

Jian Liu, *Improvements of two inequalities in an acute triangle*, **International Journal of Geometry 13(4) (2024), 63–79**, §5, Conjecture 5.2, Equation (5.4), p. 78. The original statement expressly requires an acute triangle.

[Original conjecture (PDF, p. 78)](https://ijgeometry.com/wp-content/uploads/2024/09/6.-63-79.pdf#page=16) · [Journal article](https://ijgeometry.com/product/jian-liu-improvements-of-two-inequalities-in-an-acute-triangle/)
