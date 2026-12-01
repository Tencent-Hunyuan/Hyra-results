# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-badac57db50c698a)

<!-- hyra:body -->
Proof. Let $\chi_\xi(t)=\exp(2\pi i\langle\xi,t\rangle/2^a)$. For a Fourier-domain vector $y\in\mathbb C^G$, put $y^\vee(t)=\sum_{\xi\in G}y(\xi)\chi_\xi(t)$. By character orthogonality and the problem's normalization, $\widehat{x^\vee}=x$.

We first record the external ingredient and two elementary coding facts. Price and Woodruff define a recovery scheme as a distribution of real matrices $A\in\mathbb R^{M\times n}$, chosen before the input, with its success probability required for every fixed input. We use the following support-restricted private-coin consequence of their Lemma 7.3 specialized to $p=2$. Fix constants $\alpha_0\in(0,1)$, $\pi_0\in(1/2,1)$ and a coefficient-bit constant $b$. Let $\mathcal X\subset\mathbb R^n$ be finite, with $\|x\|_2\le D$, $\|x\|_\infty\le D'$, and every coefficient expressible in at most $b\log_2 n$ bits. Suppose a randomized nonadaptive real sketch with $M$ rows, whose matrix distribution is supported on a prescribed class of $M$-row matrices and whose decoder may use private coins, recovers every $x\in\mathcal X$ from $A(x+\nu)$, with probability at least $\pi_0$, for every fixed $\nu$ satisfying $\|\nu\|_2<\alpha_0D$ and $\|\nu\|_\infty<\alpha_0D'$. Then $M\ge c_{\rm PW}\log_2|\mathcal X|$ for some $c_{\rm PW}>0$ depending only on $\alpha_0,\pi_0,b$. This is arXiv:1110.4414v2, Lemma 7.3. The private-coin/support-restricted form follows from its proof: average all coins, including the matrix distribution, against the fixed augmented-indexing hard input distribution and fix a coin string with at least the same distributional success; this leaves one deterministic matrix from the original support class with the same row count, to which the deterministic communication lower bound applies. We do not invoke Price-Woodruff Theorem 7.2, whose stated range requires failure at most $1/32$.

For $0<\gamma<1/2$, let $H_2(\gamma)=-\gamma\log_2\gamma-(1-\gamma)\log_2(1-\gamma)$. For every integer $R\ge1$ there is a binary code $V\subset\{0,1\}^R$ with minimum distance strictly larger than $\gamma R$ and

$$
\log_2|V|\ge (1-H_2(\gamma))R.
$$

Indeed, let $g=\lfloor\gamma R\rfloor$ and take a maximal code of minimum distance at least $g+1$. Radius-$g$ Hamming balls around it cover the cube. If $g=0$, the displayed bound is immediate; if $g\ge1$, the standard binomial estimate $\sum_{i\le \gamma R}\binom Ri\le2^{H_2(\gamma)R}$ follows from the probability mass of $\operatorname{Binomial}(R,\gamma)$, so the covering bound gives the claim.

Fix $\gamma=49/100$, $\rho=1-H_2(\gamma)>0$, and $\alpha_0=1/20$. Let $c_{\rm PW}^{\rm many}$ and $c_{\rm PW}^{\rm one}$ denote the lemma constants for the coefficient-bit constant $b=1$ and for $\pi_0=21/41$ and $\pi_0=9/10$, respectively. Put

$$
c_1=\min\left\{\frac45,\ \frac{\rho c_{\rm PW}^{\rm many}}2,\ \frac{\rho c_{\rm PW}^{\rm one}}2\right\}>0,
\qquad c_2=\frac{c_1}{262144}.
$$

Write

$$
\Theta=\frac1{50000\varepsilon^2},\qquad B=\frac N{2k},\qquad
\Lambda=\max\left\{1,\left\lfloor\min\{\Theta,B\}\right\rfloor\right\}.
$$

Let $\mathcal A$ satisfy the hypotheses with deterministic every-execution query cap $Q$. If $N<2k$, then $B<1$, hence $\Lambda=1$. Since $k<N$, $\min\{N,k\Lambda\}=k$. Also

$$
\frac{\varepsilon N}{1+\varepsilon}<\frac{2\varepsilon k}{1+\varepsilon}<k
$$

because $\varepsilon<1$. Thus predecessor F002, internal ID $75441f3cd9389109$, applies and gives $Q\ge(4/5)N\ge(4/5)k\ge c_1\min\{N,k\Lambda\}$.

It remains to treat $N\ge2k$. Then $B\ge1$, and the definition gives $\Lambda\le B$, so $R:=k\Lambda$ satisfies $2R\le N$. Also $R\ge k\ge2$. We fix $2R$ distinct Fourier frequencies and identify them with coordinates $1,\dots,2R$; all other coordinates of the hard inputs below are zero.

By appending repetitions of an arbitrary fixed query location to any shorter pre-answer query list and letting the decoder ignore the appended answers, we may regard $\mathcal A$ as making exactly $Q$ nonadaptive point queries. Restrict its inputs to real Fourier vectors $x\in\mathbb R^G$, with time signal $x^\vee$. For each sampled time $t$, the returned complex number is $\sum_\xi x(\xi)\chi_\xi(t)$; stack the real and imaginary parts of the corresponding coefficient row. Thus the $Q$ point queries induce a distribution over real matrices $A\in\mathbb R^{2Q\times N}$, independent of $x$ and supported on such realified point-query matrices. Run $\mathcal A$ on $x^\vee$ and replace its output $z\in\mathbb C^G$ by $\operatorname{Re}z$. The support of $\operatorname{Re}z$ is contained in that of $z$, so it has size at most $k$. For real $x$, the best $k$-sparse complex and real squared errors are equal: $\|x-\operatorname{Re}u\|_2\le\|x-u\|_2$ for every complex $u$, and real approximants are a subclass. Hence we obtain a real nonadaptive scheme with $M=2Q$ rows satisfying, for every fixed real $x$,

$$
\Pr\bigl[\|x-\operatorname{Re}z\|_2^2\le(1+\varepsilon)\sigma_k(x)_2^2\bigr]\ge\frac9{10}. \tag{0}
$$

Take a binary code $V\subset\{0,1\}^R$ as above. For $v\in V$, define $x=x(v)\in\mathbb R^N$ by

$$
x_{2i-1}=1-v_i,\qquad x_{2i}=v_i\quad(1\le i\le R),
$$

and $x_j=0$ for $j>2R$. Let $\mathcal X=\{x(v):v\in V\}$. Then $\log_2|\mathcal X|\ge\rho R$, $\|x\|_2=\sqrt R$, and $\|x\|_\infty=1$. The coefficients are $0$ or $1$, so they are one-bit expressible.

Fix $x=x(v)\in\mathcal X$ and an arbitrary perturbation $\nu\in\mathbb R^N$ with

$$
\|\nu\|_2<\alpha_0\sqrt R,\qquad \|\nu\|_\infty<\alpha_0. \tag{N}
$$

A decoder receiving $A(x+\nu)$ and knowing $A$ will recover $v$. We split according to $\Theta$.

First suppose $\Theta\ge1$. Since $B\ge1$, the maximum in the definition of $\Lambda$ is inactive:

$$
\Lambda=\lfloor\min\{\Theta,B\}\rfloor\ge1,\qquad R=k\Lambda\le k\Theta=\frac{k}{50000\varepsilon^2}.
$$

Partition the block indices into $\Lambda$ chunks $C_j=\{k(j-1)+1,\dots,kj\}$. For a chunk $C_j$, let $S_j\subset[2R]$ be the union of its two coordinates per block and let $U_j=\operatorname{supp}(x)\cap S_j$, so $|S_j|=2k$ and $|U_j|=k$. Put

$$
\mu=\sqrt{\frac{401R}{400k}}=\sqrt{\frac{401\Lambda}{400}}\ge1,
$$

let $y^{(j)}$ be $\mu$ on $S_j$ and zero elsewhere, and set $w^{(j)}=x+\nu+y^{(j)}$. The decoder computes $Aw^{(j)}=A(x+\nu)+Ay^{(j)}$ and runs the real scheme on this fixed input using fresh decoder coins for each $j$ but the same matrix $A$. The marginal success probability of the $j$-th call is at least $9/10$ by (0), because $(A,\text{fresh coins})$ has the original law on the fixed input $w^{(j)}$. Let $G_j$ be the success event.

After the $j$-th call, enlarge the output support to a set $W_j$ of size exactly $k$ by a fixed rule depending only on the output support. This is possible since $N\ge2R\ge2k>k$. Assume $G_j$. Since $W_j$ contains the actual output support,

$$
\|w^{(j)}_{\overline{W_j}}\|_2^2\le(1+\varepsilon)\sigma_k(w^{(j)})_2^2.
$$

Let $T_j=\|w^{(j)}_{\overline{U_j}}\|_2^2$. Since $|U_j|=k$, $\sigma_k(w^{(j)})_2^2\le T_j$, so

$$
\|w^{(j)}_{\overline{W_j}}\|_2^2\le(1+\varepsilon)T_j. \tag{1}
$$

Using $(a+b)^2\le2a^2+2b^2$,

$$
T_j
\le 2|S_j\setminus U_j|\mu^2+2\|\nu_{S_j\setminus U_j}\|_2^2
 +2\sum_{i\notin S_j}x_i^2+2\|\nu_{\overline{S_j}}\|_2^2.
$$

Here $|S_j\setminus U_j|=k$, $\sum_{i\notin S_j}x_i^2=R-k$, and the two displayed noise norms together are at most $\|\nu\|_2^2<R/400$. Hence

$$
T_j\le2k\mu^2+2(R-k)+\frac R{200}\le2k\mu^2+\frac{401R}{200}. \tag{2}
$$

Let $h_j=|W_j\setminus U_j|$. Because $|W_j|=|U_j|=k$, also $|U_j\setminus W_j|=h_j$. For $i\in U_j$,

$$
|w^{(j)}_i|\ge\mu+1-\alpha_0.
$$

For $i\in W_j\setminus U_j$: if $i\in S_j$, then $|w^{(j)}_i|\le\mu+\alpha_0$; if $i\notin S_j$, then $|x_i|\le1$, so $|w^{(j)}_i|\le1+\alpha_0\le\mu+\alpha_0$. Therefore

$$
\|w^{(j)}_{\overline{W_j}}\|_2^2-T_j
=\sum_{i\in U_j\setminus W_j}|w^{(j)}_i|^2-\sum_{i\in W_j\setminus U_j}|w^{(j)}_i|^2
\ge h_j(1-2\alpha_0)(1+2\mu).
$$

With $\alpha_0=1/20$, the last coefficient is at least $(9/5)\mu$. Combining with (1) and (2),

$$
h_j\frac95\mu\le\varepsilon T_j
\le\varepsilon\left(2k\mu^2+\frac{401R}{200}\right),
$$

so

$$
h_j\le\frac{5\varepsilon}{9}\left(2k\mu+\frac{401R}{200\mu}\right)
=\frac{10\varepsilon}{9}\sqrt{\frac{401}{100}kR}
$$

by the choice of $\mu$. Since $R\le k/(50000\varepsilon^2)$,

$$
h_j^2\le k^2\frac{40100}{405000000}<\frac{k^2}{10000},
\qquad\text{so }h_j<\frac{k}{100}. \tag{3}
$$

For each block in $C_j$, read $0$ if $W_j$ contains its first coordinate, read $1$ if it does not contain the first but contains the second, and read $0$ if it contains neither. Any block read incorrectly contributes at least one coordinate to the symmetric difference inside that block, hence the number of incorrect blocks in $C_j$ is at most $2h_j<k/50$ when $G_j$ occurs. Let $Y$ be the total number of correctly read bits over all $R$ blocks. Then

$$
\mathbb EY\ge\frac9{10}\cdot\frac{49}{50}R=\frac{441}{500}R,\qquad
\mathbb E(R-Y)\le\frac{59}{500}R.
$$

Markov's inequality gives, with probability at least $21/41$,

$$
R-Y\le\frac{41}{20}\cdot\frac{59}{500}R=\frac{2419}{10000}R<\frac{49}{200}R=\frac{\gamma R}{2}.
$$

The code has minimum distance $>\gamma R$, so nearest-codeword decoding then returns $v$ exactly. Thus for every fixed $x\in\mathcal X$ and every admissible $\nu$, this decoder recovers $x$ from $A(x+\nu)$ with probability at least $21/41$. Applying the Price-Woodruff consequence with $\pi_0=21/41$ gives

$$
2Q\ge c_{\rm PW}^{\rm many}\log_2|\mathcal X|\ge \rho c_{\rm PW}^{\rm many}R=\rho c_{\rm PW}^{\rm many}k\Lambda.
$$

Since $2R\le N$, $k\Lambda\le N/2<N$, so $\min\{N,k\Lambda\}=k\Lambda$. Therefore

$$
Q\ge\frac{\rho c_{\rm PW}^{\rm many}}2\min\{N,k\Lambda\}\ge c_1\min\{N,k\Lambda\}.
$$

Now suppose $\Theta<1$. Since $B\ge1$, the definition forces $\Lambda=1$ and $R=k$. We use the same set $\mathcal X$, but a simpler decoder. Given $A(x+\nu)$, run the real scheme directly on the fixed input $w=x+\nu$; no chunk offset is added. Let $G$ be its success event, of probability at least $9/10$ by (0). Let $U=\operatorname{supp}(x)$, so $|U|=k$, and enlarge the output support to a size-$k$ set $W$. Assume $G$. Put

$$
T=\|w_{\overline U}\|_2^2=\|\nu_{\overline U}\|_2^2<\alpha_0^2R=\frac{k}{400}.
$$

Since $|U|=k$, $\sigma_k(w)_2^2\le T$, and hence

$$
\|w_{\overline W}\|_2^2\le(1+\varepsilon)T. \tag{4}
$$

Let $h=|W\setminus U|$; again $|U\setminus W|=h$. For $i\in U$, $|w_i|\ge1-\alpha_0$. For $i\in W\setminus U$, $x_i=0$, so $|w_i|<\alpha_0$. Thus

$$
\|w_{\overline W}\|_2^2-T
=\sum_{i\in U\setminus W}|w_i|^2-\sum_{i\in W\setminus U}|w_i|^2
\ge h\bigl((1-\alpha_0)^2-\alpha_0^2\bigr)=\frac9{10}h.
$$

Together with (4),

$$
\frac9{10}h\le\varepsilon T<\frac{\varepsilon k}{400},
$$

so, using $\varepsilon\le1/2$,

$$
h<\frac{\varepsilon k}{360}\le\frac{k}{720}. \tag{5}
$$

Using the same per-block reading convention over all $R=k$ blocks, the estimated string has Hamming distance from $v$ at most $2h<k/360<\gamma R/2$. Hence nearest-codeword decoding returns $v$ whenever $G$ occurs. Therefore $x$ is recovered from $A(x+\nu)$ with probability at least $9/10$ for every fixed admissible $\nu$. Applying the Price-Woodruff consequence with $\pi_0=9/10$,

$$
2Q\ge c_{\rm PW}^{\rm one}\log_2|\mathcal X|\ge\rho c_{\rm PW}^{\rm one}k.
$$

Here $\Lambda=1$ and $N\ge2k$, so $\min\{N,k\Lambda\}=k$, and

$$
Q\ge\frac{\rho c_{\rm PW}^{\rm one}}2\min\{N,k\Lambda\}\ge c_1\min\{N,k\Lambda\}.
$$

This proves the first displayed bound in all cases.

It remains to prove the consequence with $c_2=c_1/262144$. Let $M_0=\min\{N,k/\varepsilon^2\}$.

If $\varepsilon\le1/512$ and $N<2k$, then $k/\varepsilon^2\ge262144k>N$, so $M_0=N$, while $\min\{N,k\Lambda\}=k\ge N/2$. If $\varepsilon\le1/512$ and $N\ge2k$, set $x_0=\min\{\Theta,B\}$. Here $\Theta>5$ and $B\ge1$, so $x_0\ge1$ and $\Lambda=\lfloor x_0\rfloor\ge x_0/2$. Consequently

$$
k\Lambda\ge\frac k2\min\left\{\frac1{50000\varepsilon^2},\frac N{2k}\right\}
=\min\left\{\frac{k/\varepsilon^2}{100000},\frac N4\right\}
\ge\frac{M_0}{100000}.
$$

Also $k\Lambda\le N/2$, so $\min\{N,k\Lambda\}=k\Lambda$. Thus $\min\{N,k\Lambda\}\ge M_0/262144$ throughout the small-$\varepsilon$ range.

If instead $1/512<\varepsilon\le1/2$, then $4\le1/\varepsilon^2<262144$. When $N<2k$, we have $k/\varepsilon^2\ge4k>N$, so $M_0=N$ and $\min\{N,k\Lambda\}=k\ge N/2$. When $N\ge2k$, we have $\min\{N,k\Lambda\}=k\Lambda\ge k$, while $M_0\le k/\varepsilon^2<262144k$. Hence again $\min\{N,k\Lambda\}\ge M_0/262144$. Combining with the first displayed bound,

$$
Q\ge c_1\min\{N,k\Lambda\}\ge\frac{c_1}{262144}\min\left\{N,\frac k{\varepsilon^2}\right\}=c_2M_0,
$$

as required.
<!-- hyra:end-body -->
