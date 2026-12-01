# HYM045 · Decreasing weighted Chebyshev norms for Jacobi weights

*HY4*

## Problem

For real parameters $a,b\ge0$ and an integer $n\ge1$, define

$$
W_n(a,b)=2^n\min_{\substack{p\in\mathbb R[t]\text{ monic}\\\deg p=n}}
\max_{-1\le t\le1}(1-t)^a(1+t)^b|p(t)|.
$$

Here monic means that the leading coefficient is one, and a weight factor with exponent zero is interpreted as one, including at the endpoints.

Prove or disprove that, whenever

$$
\left(a-\frac14\right)^2+\left(b-\frac14\right)^2>\frac{1.184}{8},
$$

the sequence satisfies

$$
W_{n+1}(a,b)\le W_n(a,b)\qquad\text{for every integer }n\ge1,
$$

with

$$
\lim_{n\to\infty}W_n(a,b)=2^{1-a-b}.
$$

The numerical constant $1.184$ is part of the original conjecture.

## Solution

The proposed statement is **false**. The limit assertion is true, but the monotonicity assertion fails already for $n=1$.

The statement is the decreasing half of Conjecture 5.2 in the arXiv v1 of Christiansen–Rubin, *Chebyshev polynomials related to Jacobi weights* (arXiv:2409.02623v1); the published version is *IMRN* 2025, article rnaf281, DOI `10.1093/imrn/rnaf281`. Christiansen–Rubin proved the asymptotic statement (their Theorem 1.4) but not this monotonicity claim.

Below I give a rational counterexample.

### 1. The limit is nevertheless correct

I record this separately because the problem statement includes it. We use Bernstein’s sharp $L^\infty$ Chebyshev asymptotic, in the form quoted by Christiansen–Rubin (arXiv:2409.02623v1, Theorem 1.1; original: S. Bernstein, *Sur les polynômes orthogonaux relatifs à un segment fini*, J. Math. Pures Appl. 9 (1930), 127–177, and 10 (1931), 219–286).

**Bernstein’s theorem (special case needed).** If

$$
w(t)=w_0(t)\prod_{j=1}^m |t-c_j|^{s_j},\qquad c_j\in[-1,1],\ s_j\ge0,
$$

where $w_0$ is Riemann integrable and $0<M^{-1}\le w_0(t)\le M<\infty$ on $[-1,1]$, then

$$
\min_{\substack{p\ \mathrm{monic}\\ \deg p=n}}\|wp\|_{[-1,1]}
\sim
2^{1-n}\exp\left\{\frac1\pi\int_{-1}^1\frac{\log w(t)}{\sqrt{1-t^2}}\,dt\right\}.
$$

For $w_{a,b}(t)=(1-t)^a(1+t)^b$ with $a,b\ge0$, the hypotheses hold with $w_0\equiv1$, $c_1=1$, $c_2=-1$, $s_1=a$, $s_2=b$. Also, with $t=\cos\theta$,

$$
\frac1\pi\int_{-1}^1\frac{\log(1-t)}{\sqrt{1-t^2}}\,dt
=
\frac1\pi\int_0^\pi \log(1-\cos\theta)\,d\theta
=
-\log2,
$$

using $\int_0^{\pi/2}\log\sin u\,du=-(\pi/2)\log2$; similarly the integral of $\log(1+t)$ is $-\log2$. Hence

$$
E_n(a,b):=\min_{\substack{p\ \mathrm{monic}\\ \deg p=n}}\|w_{a,b}p\|_{[-1,1]}
\sim 2^{1-n-a-b},
$$

so indeed

$$
\lim_{n\to\infty}W_n(a,b)=2^{1-a-b}.
$$

So the only possible failure is monotonicity, and it does fail.

### 2. A counterexample to monotonicity under the stated hypothesis

Take

$$
a=\frac{11}{100},\qquad b=\frac{1521}{2500}.
$$

Then $a,b\ge0$, and

$$
\left(a-\frac14\right)^2+\left(b-\frac14\right)^2
=
\left(-\frac7{50}\right)^2+\left(\frac{224}{625}\right)^2
=
\frac{231329}{1562500}.
$$

Since

$$
\frac{1.184}{8}=\frac{37}{250}=\frac{231250}{1562500},
$$

we have

$$
\left(a-\frac14\right)^2+\left(b-\frac14\right)^2-\frac{1.184}{8}
=
\frac{79}{1562500}>0.
$$

Thus this $(a,b)$ satisfies the hypothesis of the conjecture.

We prove that

$$
W_2(a,b)>W_1(a,b).
$$

All decimal inequalities below are outward-rounded interval inequalities from the displayed rational inputs. Since the exponents are rational ($a=275/2500$, $b=1521/2500$), each such inequality can also be checked exactly by raising both sides to the $2500$-th power.

#### 2.1 Upper bound for $W_1$

Let

$$
r=\frac{386802046}{10^9},\qquad p_1(t)=t-r.
$$

Then $p_1$ is monic of degree $1$, so

$$
W_1(a,b)\le 2\max_{-1\le t\le1}F(t),
\qquad
F(t):=(1-t)^a(1+t)^b|t-r|.
$$

Since $a,b>0$, $F(-1)=F(r)=F(1)=0$. On each of the intervals $(-1,r)$ and $(r,1)$, $F$ is positive and its stationary points satisfy

$$
-\frac{a}{1-t}+\frac{b}{1+t}+\frac{1}{t-r}=0.
$$

After clearing denominators this becomes the quadratic

$$
H(t):=(a+b+1)t^2+\bigl((a-b)-(a+b)r\bigr)t-\bigl(1+(a-b)r\bigr)=0.
$$

For the above rational $a,b,r$, direct rational evaluation gives the signs

$$
H(-0.495771)>0,\quad H(-0.495770)<0,\quad
H(0.947515)<0,\quad H(0.947516)>0.
$$

Thus the two stationary points $u<v$ lie in

$$
u\in(-0.495771,-0.495770),\qquad v\in(0.947515,0.947516).
$$

These are the maxima on the two sign intervals of $p_1$. Hence, using interval arithmetic,

$$
\begin{aligned}
F(u)
&\le (1.495771)^a(0.504230)^b(0.882573046)
 =0.60822618\ldots<0.60823,\\
F(v)
&\le (0.052485)^a(1.947516)^b(0.560714)
 =0.60822677\ldots<0.60823.
\end{aligned}
$$

Therefore

$$
W_1(a,b)<2(0.60823)=1.21646. \tag{1}
$$

#### 2.2 Lower bound for $W_2$

We use an elementary duality bound. Let

$$
x_0=-\frac{784210710}{10^9},\quad
x_1=\frac{261514069}{10^9},\quad
x_2=\frac{979143317}{10^9},
$$

and define

$$
\lambda_i=\frac1{\prod_{j\ne i}(x_i-x_j)}.
$$

If $q(t)=t^2+\alpha t+\beta$ is any monic quadratic, then the leading-coefficient identity in Lagrange interpolation gives

$$
\sum_{i=0}^2\lambda_i q(x_i)=1.
$$

Let $w(t)=(1-t)^a(1+t)^b$. Then

$$
1
\le \sum_{i=0}^2 |\lambda_i|\,|q(x_i)|
\le \|wq\|_{[-1,1]}\sum_{i=0}^2\frac{|\lambda_i|}{w(x_i)}.
$$

Consequently, if

$$
S:=\sum_{i=0}^2\frac{|\lambda_i|}{w(x_i)},
$$

then every monic quadratic $q$ satisfies $\|wq\|_{[-1,1]}\ge S^{-1}$, and hence

$$
W_2(a,b)=4\min_{\substack{q\ \mathrm{monic}\\ \deg q=2}}\|wq\|_{[-1,1]}
\ge \frac4S. \tag{2}
$$

For the three rational points displayed above, interval arithmetic gives

$$
\frac{|\lambda_0|}{w(x_0)}<1.29349,\qquad
\frac{|\lambda_1|}{w(x_1)}<1.19615,\qquad
\frac{|\lambda_2|}{w(x_2)}<0.79850.
$$

Indeed the actual values begin as

$$
1.29348152\ldots,\qquad 1.19614016\ldots,\qquad 0.79848474\ldots.
$$

Therefore

$$
S<1.29349+1.19615+0.79850=3.28814.
$$

From (2),

$$
W_2(a,b)>\frac4{3.28814}=1.21649321\ldots>1.21646. \tag{3}
$$

Combining (1) and (3),

$$
W_2(a,b)>W_1(a,b).
$$

Thus the conjectured implication is false: the displayed $(a,b)$ satisfies

$$
\left(a-\frac14\right)^2+\left(b-\frac14\right)^2>\frac{1.184}{8},
$$

but $W_{n+1}(a,b)\le W_n(a,b)$ fails for $n=1$.

### Conclusion

The statement in the problem is disproved. The limit

$$
\lim_{n\to\infty}W_n(a,b)=2^{1-a-b}
$$

is true for all $a,b\ge0$ by Bernstein’s theorem, but the claimed monotonicity under the $1.184$-circle condition is false.

## Source

Jacob S. Christiansen and Olof Rubin, *Chebyshev polynomials related to Jacobi weights*, **arXiv:2409.02623v1**, **Conjecture 5.2(2), PDF p. 18**. The parameters $a,b$ used here are denoted $\rho_\alpha,\rho_\beta$ in the source. Published in **International Mathematics Research Notices (2025), no. 18, rnaf281**.

[Conjecture 5.2(2) (PDF, p. 18)](https://arxiv.org/pdf/2409.02623v1#page=18) · [arXiv:2409.02623v1](https://arxiv.org/abs/2409.02623v1)
