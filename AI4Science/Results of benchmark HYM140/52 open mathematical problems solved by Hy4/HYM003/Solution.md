# HYM003 · Longest arithmetic progressions in a centred reduced residue system

*HY4*

## Problem

Let $n$ be an even squarefree positive integer with at least three prime factors. Let $p$ be the greatest prime factor of $n$, and put $d=n/p$. Define the centred reduced residue system

$$
R(n)=\left\{a\in\mathbb Z:-\frac n2<a\le\frac n2,\ \gcd(a,n)=1\right\}.
$$

Let $g(n)$ be the maximum number of terms in an arithmetic progression with positive integer common difference whose terms all belong to $R(n)$.

Prove or disprove that, whenever $d<2p$,

$$
g(n)=\left\lfloor p-\frac{2p}{d}\right\rfloor.
$$

## Solution

The proposed formula is **true**.

**Literature note.** Related work includes Pongsriiam, *Longest arithmetic progressions in reduced residue systems*, J. Number Theory **183** (2018), 309–325, and Chen–Lei, *Arithmetic progressions in the least positive reduced residue systems*, J. Number Theory **190** (2018), 303–310, as well as Stumpf, *A short note on reduced residues*, Integers **17** (2017), A4. They study least-positive and related representative conventions. The proof below is self-contained for the particular centred system $R(n)$.

---

Let

$$
d=2D .
$$

Since $n$ is squarefree and even and has at least three prime factors, $D$ is odd, squarefree, and $D>1$; also $p\nmid D$. The hypothesis $d<2p$ is exactly

$$
D<p .
$$

Finally,

$$
p-\frac{2p}{d}=p-\frac pD .
$$

Put

$$
A:=p-\frac pD,\qquad F:=\lfloor A\rfloor .
$$

We shall prove $g(n)=F$.

### 1. Preliminary estimates

Let $s$ be the largest prime divisor of $d$. We need three elementary consequences of the assumptions:

$$
F\le p-2,\qquad 2F\ge p+1,\qquad F\ge s. \tag{1}
$$

The first follows from $D<p$: then $p/D>1$, so

$$
A=p-\frac pD<p-1,
$$

and, since $F$ is an integer, $F\le p-2$.

For the second, note that $p$ is an odd prime and $D\ge3$. Also $p\ge5$. Now

$$
A-\frac{p+1}{2}
=\frac{2pD-2p-pD-D}{2D}
=\frac{p(D-2)-D}{2D}.
$$

Since $p\ge5$ and $D\ge3$,

$$
p(D-2)-D\ge 5(D-2)-D=4D-10>0.
$$

Thus $A\ge (p+1)/2$. Because $(p+1)/2$ is an integer, $F\ge (p+1)/2$, proving $2F\ge p+1$.

It remains to prove $F\ge s$. Write $D=sE$, where $E\ge1$ is odd. The inequality $A\ge s$ is equivalent to

$$
p(D-1)\ge sD. \tag{2}
$$

If $E=1$, then $D=s$. Since $p>s$ and both are odd primes, $p\ge s+2$, and hence

$$
p(D-1)=p(s-1)\ge (s+2)(s-1)=s^2+s-2\ge s^2=sD.
$$

If $E>1$, then $E\ge3$, and $D<p$. Therefore

$$
p(D-1)>D(D-1)\ge sD,
$$

because $D-1=sE-1\ge s$. Thus (2) holds in all cases, so $A\ge s$, and since $s$ is an integer, $F\ge s$. This proves (1).

We also record the following elementary lemma.

**Lemma.** Let $r\mid n$ be prime. If an arithmetic progression $a,a+q,\dots,a+(L-1)q$ is contained in $R(n)$ and $r\nmid q$, then $L\le r-1$.

**Proof.** If $L\ge r$, then the indices $0,1,\dots,r-1$ all occur. Since $q$ is invertible modulo $r$, exactly one of $a+iq$ with $0\le i<r$ is $0\pmod r$. That term is not coprime to $n$, a contradiction. $\square$

### 2. Lower bound: $g(n)\ge F$

Consider the arithmetic progression

$$
x_i=(i+1)d-(D-2)p,\qquad 0\le i<F,
$$

with common difference $d>0$.

First, its members lie in the correct interval. We have

$$
x_0=d-(D-2)p=2D-pD+2p=-pD+2(D+p)>-pD=-\frac n2.
$$

Also

$$
x_{F-1}=Fd-(D-2)p=2DF-pD+2p.
$$

The inequality $x_{F-1}\le pD=n/2$ is equivalent to

$$
F\le p-\frac pD=A,
$$

which holds by definition of $F$.

Now check coprimality. For $i<F$,

$$
x_i=2D(i+1)-pD+2p.
$$

If $r\mid D$ is odd, then

$$
x_i\equiv 2p\not\equiv0\pmod r.
$$

Also $x_i$ is odd, because $2D(i+1)$ and $2p$ are even while $pD$ is odd. Finally,

$$
x_i\equiv (i+1)d\pmod p.
$$

Since $1\le i+1\le F\le p-2<p$, and $p\nmid d$, we have $p\nmid x_i$. Therefore $\gcd(x_i,n)=1$ for every $0\le i<F$. Hence $R(n)$ contains an arithmetic progression of length $F$, so

$$
g(n)\ge F.
$$

### 3. Upper bound: $g(n)\le F$

It is enough to rule out an arithmetic progression of length $F+1$, because any longer progression contains its first $F+1$ terms as such a progression.

Assume, for contradiction, that

$$
a,\ a+q,\ \dots,\ a+Fq
$$

all lie in $R(n)$, with $q>0$. Since $a>-pD$ and $a+Fq\le pD$, and since these are integers,

$$
Fq\le 2pD-1=pd-1. \tag{3}
$$

Let $r$ be any prime divisor of $d$. Since $r\le s\le F$, our assumed progression has length $F+1\ge r+1$. By the lemma, if $r\nmid q$, its length would be at most $r-1$, impossible. Hence every $r\mid d$ divides $q$, and since $d$ is squarefree,

$$
d\mid q.
$$

Write $q=md$ with $m\ge1$. From (3),

$$
Fmd\le pd-1,
$$

so

$$
mF\le p-1 \tag{4}
$$

because $mF$ is an integer. But $2F\ge p+1$ by (1). If $m\ge2$, then $mF\ge2F\ge p+1$, contradicting (4). Therefore

$$
m=1,\qquad q=d. \tag{5}
$$

Since $p\nmid d$, and since $F\le p-2$, the length $F+1$ is at most $p-1$. There is a unique $\alpha\in\{0,1,\dots,p-1\}$ such that

$$
a+\alpha d\equiv0\pmod p.
$$

Because the terms with indices $0,\dots,F$ are all coprime to $p$, we must have

$$
F+1\le \alpha\le p-1. \tag{6}
$$

Define $\ell\in\mathbb Z$ by

$$
\ell p=a+\alpha d.
$$

Modulo $d$, this gives $\ell p\equiv a\pmod d$. Since $\gcd(a,d)=1$ and $\gcd(p,d)=1$,

$$
\gcd(\ell,d)=1. \tag{7}
$$

Now put

$$
C:=p-F.
$$

Since $p$ is an integer,

$$
C=p-\left\lfloor p-\frac pD\right\rfloor=\left\lceil \frac pD\right\rceil.
$$

In particular,

$$
C-1<\frac pD. \tag{8}
$$

Also set

$$
b:=\alpha-F .
$$

By (6),

$$
1\le b\le C-1,\qquad 1\le p-\alpha\le C-1. \tag{9}
$$

Finally write

$$
y:=\ell-D.
$$

From $a=\ell p-\alpha d=(D+y)p-2D\alpha>-pD$, we get

$$
y>-\frac{2D(p-\alpha)}p. \tag{10}
$$

From the last term $a+Fd=\ell p-bd=(D+y)p-2Db\le pD$, we get

$$
y\le \frac{2Db}p. \tag{11}
$$

Using (8) and (9),

$$
\frac{2Db}p\le \frac{2D(C-1)}p<2
$$

and

$$
-\frac{2D(p-\alpha)}p\ge -\frac{2D(C-1)}p>-2.
$$

Together with (10) and (11), this yields

$$
-2<y<2. \tag{12}
$$

Now $D$ is odd, and $\ell$ is coprime to $d=2D$; hence $\ell$ is odd. Therefore $y=\ell-D$ is even. The only even integer satisfying (12) is $y=0$. Thus $\ell=D$. But $D>1$, so

$$
\gcd(\ell,d)=\gcd(D,2D)=D>1,
$$

contradicting (7). Hence no progression of length $F+1$ lies in $R(n)$, and therefore

$$
g(n)\le F.
$$

Combining the lower and upper bounds gives

$$
g(n)=F=\left\lfloor p-\frac pD\right\rfloor
=\left\lfloor p-\frac{2p}{d}\right\rfloor .
$$

Thus the asserted formula holds for every admissible $n$ with $d<2p$.

## Source

Chaninat Phothila, Natthakan Thoket, and Narakorn Rompurk Kanasri, *Length of the Longest Arithmetic Progressions in a Certain Reduced Residue System*, **Integers 26 (2026), A6**, the unnumbered conjecture at the end of §2, p. 14, specifically the case $d<2\operatorname{gpf}(n)$.

[Journal volume (A6)](https://math.colgate.edu/~integers/vol26.html)
