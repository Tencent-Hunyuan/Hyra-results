# HYM002 · Log-balancedness of a Catalan–Fibonacci convolution

*HY4*

## Problem

Let the Fibonacci numbers be defined by

$$
F_0=0,\qquad F_1=1,\qquad F_{n+1}=F_n+F_{n-1}\quad(n\ge1),
$$

and let $C_n=\binom{2n}{n}/(n+1)$ be the $n$-th Catalan number. Define

$$
a_n=\sum_{k=0}^n\binom nk C_{n-k}F_k,\qquad n\ge0.
$$

Prove or disprove that $(a_n)_{n\ge1}$ is log-balanced; explicitly, that

$$
a_n^2\le a_{n-1}a_{n+1}\le\frac{n+1}{n}a_n^2
\qquad\text{for every integer }n\ge2.
$$

## Solution

The assertion is **true**.

### 1. Literature remarks

The name “log-balanced” is due to Došlić, *Log-balanced combinatorial sequences*, Int. J. Math. Math. Sci. 2005 (DOI 10.1155/IJMMS.2005.507).  In the positive-index convention used here the desired inequalities are equivalent to the ratio inequalities

$$
r_n\le r_{n+1}\le \frac{n+1}{n}r_n,\qquad r_n=\frac{a_{n+1}}{a_n}.
$$

Several tempting black-box results do **not** apply.  Davenport–Pólya, *On the product of two power series*, Canad. J. Math. 1 (1949), and Zhao, *The Log-Balancedness of Combinatorial Sequences*, Sarajevo J. Math. 11 (2015), give preservation under binomial convolution, but they require the two factors to be positive log-convex/log-balanced; our Fibonacci factor has $F_0=0$ and, by Cassini,

$$
F_{n-1}F_{n+1}-F_n^2=(-1)^n,
$$

so it is not log-convex.  Moment/Pólya-frequency criteria (e.g. Wang–Zhu, Adv. Appl. Math. 81 (2016)) also fail at $a_0=0$.  The proof below is therefore self-contained; the cited literature explains why we do not invoke those closure theorems.

### 2. Generating function and recurrence

Let

$$
C(x)=\sum_{n\ge0}C_nx^n=\frac{1-\sqrt{1-4x}}{2x},\qquad
\phi=\frac{1+\sqrt5}{2},\quad \psi=\frac{1-\sqrt5}{2}.
$$

For fixed $r$,

$$
\sum_{n\ge0}\left(\sum_{k=0}^n\binom nk C_{n-k}r^k\right)x^n
=\sum_{m,j\ge0}\binom{m+j}{j}C_m r^j x^{m+j}
=\frac{1}{1-rx}\,C\!\left(\frac{x}{1-rx}\right).
$$

Using $F_k=(\phi^k-\psi^k)/\sqrt5$, the ordinary generating function $A(x)=\sum_{n\ge0}a_nx^n$ is

$$
A(x)=\frac{1}{\sqrt5}\left\{
\frac{C\!\left(x/(1-\phi x)\right)}{1-\phi x}
-\frac{C\!\left(x/(1-\psi x)\right)}{1-\psi x}\right\}.
$$

Equivalently,

$$
A(x)=\frac1{2\sqrt5\,x}\left(
\sqrt{\frac{1-(\psi+4)x}{1-\psi x}}
-\sqrt{\frac{1-(\phi+4)x}{1-\phi x}}
\right).                                      \tag{1}
$$

Clearing the two radicals gives the algebraic equation

$$
5x^2(1-x-x^2)^2A(x)^4
-(1-5x+x^2)(1-x-x^2)A(x)^2+x^2=0.               \tag{2}
$$

Implicit differentiation of (2) (or direct substitution of (1)) gives the following linear differential equation, written after multiplying by $x^4$:

$$
\begin{aligned}
0={}&11x^3(x^2+x-1)(19x^2-9x+1)A'''(x)\\
&+x^2(1501x^4+416x^3-725x^2+86x+9)A''(x)\\
&+2x(1121x^4+158x^3+54x^2-146x+21)A'(x)\\
&+2(247x^4+72x^3+56x-21)A(x).                    \tag{3}
\end{aligned}
$$

Dividing (3) by $x^4$ and extracting the coefficient of $x^n$ yields the recurrence, valid for $n\ge0$,

$$
\begin{aligned}
&19(n+1)(n+2)(11n+13)a_n
+2(55n^3+208n^2+311n+230)a_{n+1}\\
&\quad+2(55n^3+373n^2+674n+206)a_{n+3}\\
&=(n+2)(297n^2+1022n+617)a_{n+2}
 +(n+3)(n+5)(11n+2)a_{n+4}.                        \tag{R}
\end{aligned}
$$

For $n\ge1$ put

$$
r_n=\frac{a_{n+1}}{a_n}.
$$

For $n\ge1$, (R) becomes

$$
r_{n+3}
=\alpha_n-\frac{\beta_n}{r_{n+2}}
+\frac{\gamma_n}{r_{n+2}r_{n+1}}
+\frac{\delta_n}{r_{n+2}r_{n+1}r_n},                \tag{4}
$$

where

$$
\begin{aligned}
\alpha_n&=\frac{2(55n^3+373n^2+674n+206)}{(n+3)(n+5)(11n+2)},\\
\beta_n&=\frac{(n+2)(297n^2+1022n+617)}{(n+3)(n+5)(11n+2)},\\
\gamma_n&=\frac{2(55n^3+208n^2+311n+230)}{(n+3)(n+5)(11n+2)},\\
\delta_n&=\frac{19(n+1)(n+2)(11n+13)}{(n+3)(n+5)(11n+2)}.
\end{aligned}
$$

### 3. Ratio enclosures

Let

$$
\lambda=\phi+4=\frac{9+\sqrt5}{2}.
$$

Then

$$
\lambda^2-9\lambda+19=0,\qquad \lambda>\frac{2809}{500},    \tag{5}
$$

the last inequality because $250\sqrt5>559$ (and $250^2\cdot5=312500>312481=559^2$).

Define, for $n\ge1$,

$$
\ell_n=\frac{\lambda n}{n+\frac32-\frac1{10n}}
      =\frac{10\lambda n^2}{10n^2+15n-1},
\qquad
u_n=\frac{\lambda n}{n+\frac32-\frac7{10n}}
      =\frac{10\lambda n^2}{10n^2+15n-7}.
$$

Clearly $0<\ell_n<u_n$.  We shall prove

$$
\ell_n\le r_n\le u_n\qquad(n\ge18).                         \tag{6}
$$

#### Base of the induction

Directly from the definition,

$$
\begin{array}{c|rrrrrrrrrrrrrrrrrrrrr}
n&1&2&3&4&5&6&7&8&9&10&11&12&13&14&15&16&17&18&19&20&21\\ \hline
a_n&1&3&11&43&180&790&3590&16745&79705&385615&1890747&9375216&46931897&236873261&1204089630&6159064015&31678706490&163739008070&850051218980&4430529313065&23175017046351
\end{array}
$$

These exact values give

$$
a_n^2\le a_{n-1}a_{n+1}\le\frac{n+1}{n}a_n^2\qquad(2\le n\le18),
$$

and

$$
\ell_{18}<r_{18}<u_{18},\qquad
\ell_{19}<r_{19}<u_{19},\qquad
\ell_{20}<r_{20}<u_{20}.
$$

(There are only these finitely many checks; comparisons with $\lambda$ are checked exactly by writing $\lambda=(9+\sqrt5)/2$ and squaring once.)

#### Propagation step

Assume $n\ge18$ and $\ell_j\le r_j\le u_j$ for $j=n,n+1,n+2$.  We prove the same for $j=n+3$.

First note some elementary bounds.  For $n\ge18$,

$$
\ell_n>\lambda\frac{n}{n+3/2}>\frac{2809}{500}\frac{n}{n+3/2}>5,
\qquad u_n>\ell_n>5.
$$

Also, with $D_n=(n+3)(n+5)(11n+2)$,

$$
12D_n-\{2(55n^3+208n^2+311n+230)\}
 =22n^3+664n^2+1550n-100>0,
$$

$$
20D_n-19(n+1)(n+2)(11n+13)
 =11n^3+926n^2+2461n+106>0,
$$

so $\gamma_n<12$, $\delta_n<20$.  Moreover

$$
\{(n+2)(297n^2+1022n+617)\}-16D_n
 =121n^3+176n^2-235n+754>0,
$$

so $\beta_n>16$.  Hence, for any allowed $x=r_n,\ y=r_{n+1}$,

$$
K(x,y):=\frac{\gamma_n}{y}+\frac{\delta_n}{xy}-\beta_n
 <\frac{12}{5}+\frac{20}{25}-16<0.                    \tag{7}
$$

Formula (4) is

$$
r_{n+3}=\alpha_n+\frac{K(r_n,r_{n+1})}{r_{n+2}}.
$$

Since $K$ is decreasing in $x$ and $y$, and the coefficient in (7) is negative, for

$$
K_{\min}=\frac{\gamma_n}{u_{n+1}}+\frac{\delta_n}{u_nu_{n+1}}-\beta_n,\qquad
K_{\max}=\frac{\gamma_n}{\ell_{n+1}}+\frac{\delta_n}{\ell_n\ell_{n+1}}-\beta_n
$$

we have

$$
\alpha_n+\frac{K_{\min}}{\ell_{n+2}}\le r_{n+3}\le
\alpha_n+\frac{K_{\max}}{u_{n+2}}.                         \tag{8}
$$

It remains to check that the left term is at least $\ell_{n+3}$ and the right term is at most $u_{n+3}$.

For $n=m+18$ these two inequalities are certified as follows.  The denominators in the following identities are strictly positive for $n\ge18$.  For the lower bound, set

$$
D_-(n)=\alpha_n+\frac{K_{\min}}{\ell_{n+2}}-\ell_{n+3},
$$

and

$$
\Delta_-(n)=1000\lambda^3 n^2(n+1)^2(n+2)(n+3)(n+5)(11n+2)(10n^2+75n+134).
$$

A direct expansion using $\lambda^2=9\lambda-19$ gives

$$
1000\,\Delta_-(m+18)D_-(m+18)
=\sum_{i=0}^8\{P^-_i(1000\lambda-5618)+R^-_i\}m^i,
$$

where

$$
\begin{aligned}
P^-={}&(95274302614148160,41125692431162160,7760315569730720,836103094593580,\\
&56256679241800,2420601927700,65044230700,997960000,6693500),\\
R^-={}&(206542593896906880,5282345157543194880,1928484952191015960,303257401745122440,\\
&26517139218252400,1391304448868600,43789886697600,765424780000,5731583000).
\end{aligned}
$$

All entries of $P^-$ and $R^-$ are positive, and $1000\lambda-5618>0$ by (5).  Thus $D_-(n)>0$ for $n\ge18$.

For the upper bound, set

$$
D_+(n)=u_{n+3}-\alpha_n-\frac{K_{\max}}{u_{n+2}},
$$

and

$$
\Delta_+(n)=1000\lambda^3 n^2(n+1)^2(n+2)(n+3)(n+5)(11n+2)(10n^2+75n+128).
$$

Similarly,

$$
1000\,\Delta_+(m+18)D_+(m+18)
=\sum_{i=0}^8\{P^+_i(1000\lambda-5618)+R^+_i\}m^i,
$$

where

$$
\begin{aligned}
P^+={}&(49810320312389280,21106161933090480,3899610957682360,410352116701940,\\
&26899254579200,1124781653900,29297221700,434582000,2810500),\\
R^+={}&(9043828117702691040,6481125130516976640,1638027944025807480,214131680083468920,\\
&16503048150725600,782904655760200,22565167485600,363594176000,2517889000).
\end{aligned}
$$

Again all entries are positive; hence $D_+(n)>0$ for $n\ge18$.

Together with (8), this proves $\ell_{n+3}\le r_{n+3}\le u_{n+3}$.  Thus (6) holds for all $n\ge18$.

### 4. Finishing the two inequalities

First, for $n\ge2$, a direct simplification gives

$$
\ell_n-u_{n-1}
=\frac{10\lambda(9n^2-17n+1)}
{(10n^2-5n-12)(10n^2+15n-1)}.                         \tag{9}
$$

For $n\ge2$, all factors on the right are positive.  Hence $\ell_n>u_{n-1}$.

Second, for $n\ge3$,

$$
\frac{n+1}{n}\ell_{n-1}-u_n
=\frac{10\lambda(10n^4-26n^3+2n^2+22n-7)}
{n(10n^2-5n-6)(10n^2+15n-7)}.                          \tag{10}
$$

Indeed the denominator is positive, and the numerator is positive because
$10n^4-26n^3=n^3(10n-26)>0$ and $2n^2+22n-7>0$ for $n\ge3$.

Now take $n\ge19$.  From (6), $r_n\in[\ell_n,u_n]$ and $r_{n-1}\in[\ell_{n-1},u_{n-1}]$.  By (9),

$$
r_n\ge \ell_n>u_{n-1}\ge r_{n-1},
$$

which is exactly

$$
a_n^2\le a_{n-1}a_{n+1}.
$$

By (10),

$$
r_n\le u_n<\frac{n+1}{n}\ell_{n-1}\le \frac{n+1}{n}r_{n-1},
$$

which is exactly

$$
a_{n-1}a_{n+1}\le\frac{n+1}{n}a_n^2.
$$

The remaining cases $2\le n\le18$ were checked exactly in the base step.  Therefore the required double inequality holds for every $n\ge2$.  $\square$

## Source

Krzysztof Kowitz and Feng-Zhen Zhao, *The Log-Balancedness of the Sequences for the Product of Fibonacci and Some Combinatorial Numbers*, **Journal of Integer Sequences 29 (2026), Article 26.5.8**, §4, “Concluding remarks,” the unnumbered conjecture for the Catalan–Fibonacci convolution sequence.

[Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.html) · [PDF](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf)
