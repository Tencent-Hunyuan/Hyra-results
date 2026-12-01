# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-bb1d2ccc2c95eadf)

<!-- hyra:body -->
Proof. We first prove the explicit-$Q$ claim. Let $x$ be an input, let $N=|x|$ be its ordinary input length, and parse

$$
x=(1^n,E,a,b),\qquad E=(e_1,\ldots,e_M),\qquad H_E=\sum_{i=1}^M(h)_{e_i}.
$$

The encoding has $n\le N$ and $M\le N$, because $n$ is written in unary and each listed edge occupies at least one input symbol. The two orientations are treated as distinct ordered pairs. We use $W=\max\{N,2\}$ witness qubits and identify the first $n$ with the input system; extra witness qubits are unused, so tensoring with identity does not change any extremal eigenvalue.

Since $h$ is fixed and effectively approximable, fix once and for all a rational $K\ge1$ such that every row and column absolute sum of $h$ is at most $K$. Such a $K$ may be hardwired: approximate all entries once to error $1/8$, let $A$ be the maximum absolute value of the returned rationals, and take a rational $K>4(A+1/8)$. Then $\|h\|\le K$, because $\|h\|_1\le K$ and $\|h\|_\infty\le K$. Hence, for every input,

$$
-MK\le -\|H_E\|\le \lambda_{\min}(H_E)\le \|H_E\|\le MK\le NK.
$$

For each positive integer $N$ define $\Lambda_N=2NK$ and choose

$$
\Gamma_N=2^{r_\Gamma},\qquad r_\Gamma=\left\lceil\log_2(32\Lambda_N)\right\rceil,
$$

so $32\Lambda_N\le \Gamma_N<64\Lambda_N=128NK$. The threshold algorithm, given $1^N$, outputs

$$
s_N=\frac34,\qquad c_N=\frac34+\frac{1}{16Q(N)\Gamma_N}.
$$

These are exact rationals computable in deterministic polynomial time from $1^N$ and the hardwired rational data $K,Q$. Also $1/2\le s_N<c_N<1$, and

$$
c_N-s_N=\frac{1}{16Q(N)\Gamma_N}\ge \frac{1}{2048K\,N\,Q(N)},
$$

an inverse-polynomial function of $N$. If an input does not satisfy $a<b$, the circuit algorithm below may output an arbitrary fixed circuit; this is outside the promise. Hence assume $a<b$ and put $g=b-a>0$.

The circuit algorithm first handles cases whose answer is forced by the crude spectral interval $[ -NK,NK]$. If $b>\Lambda_N$, no valid NO instance exists, because $\lambda_{\min}(H_E)\le NK<\Lambda_N<b$. The algorithm outputs a constant-acceptance circuit: prepare one extra $|+\rangle$ ancilla and reversibly swap it with the designated output qubit initialized to $|0\rangle$, so the $X$-measurement accepts with probability $1$. Every promised input in this branch is YES and meets $c_N$. If $a<-\Lambda_N$, no valid YES instance exists, because $\lambda_{\min}(H_E)\ge -NK>-\Lambda_N>a$. The algorithm outputs the circuit that leaves the output qubit at $|0\rangle$; its $X$-acceptance probability is $1/2$. Every promised input in this branch is NO and has acceptance probability below $s_N=3/4$.

Assume now

$$
-\Lambda_N\le a<b\le\Lambda_N. \tag{1}
$$

If $M=0$, then $H_E=0$. If $a\ge0$, the promised instance is YES and the algorithm outputs the constant-acceptance circuit. If $a<0$, a promised instance must satisfy $b\le0$ (otherwise neither alternative holds), hence is NO, and the algorithm outputs the constant-half circuit. If $a<0<b$ the input is outside the promise, so the same arbitrary choice is harmless. This completes $M=0$.

For the rest assume $M>0$. Set

$$
t=\frac{a+b}{2}.
$$

Choose nonnegative integers $u,v$ by

$$
u=\left\lceil\log_2\left(1+\max\left\{\frac{4N}{K},\frac{128M}{g}\right\}\right)\right\rceil,\qquad
v=\left\lceil\log_2\left(1+\frac{128}{g}\right)\right\rceil.
$$

Thus $\epsilon:=2^{-u}$ satisfies $\epsilon\le K/(4N)$ and $\epsilon\le g/(128M)$, and $2^{-v}<g/128$. In all cases $u,v$ are polynomially bounded in $N$: on promised inputs this follows from $g\ge1/Q(N)$, and even off the promise the thresholds are written with at most $N$ bits, so $-\log_2 g=O(N)$.

Using the approximation algorithm for $h$, compute rational numbers within $2^{-(u+2)}$ of the entries, copying upper-triangular values to their symmetric partners. Round each to the nearest dyadic grid $2^{-u}\mathbb Z$. For off-diagonal entries, if the rounded value is positive, replace it by $0$; for diagonal entries keep the rounded value. This gives a real symmetric dyadic stoquastic matrix $\tilde h=(\tilde h_{pq})_{p,q\in\{0,1\}^2}$ with denominator $2^u$ in every entry and

$$
|\tilde h_{pq}-h_{pq}|<\epsilon
$$

for every $p,q$. Indeed, the rounding and the initial approximation together give error $<\epsilon$, and for an off-diagonal entry with rounded value $r>0$ one has $h_{pq}\le0$ and $|r-h_{pq}|<\epsilon$, hence $h_{pq}\in(-\epsilon,0]$ and replacing $r$ by $0$ keeps the error $<\epsilon$. Let

$$
\tilde H=\sum_{i=1}^M(\tilde h)_{e_i}.
$$

By the Frobenius-norm bound,

$$
\|\tilde h-h\|\le \|\tilde h-h\|_F\le4\epsilon,
\qquad\text{so}\qquad
\|\tilde H-H_E\|\le4M\epsilon\le \frac g{32}. \tag{2}
$$

Also, with $\rho_q(h)=\sum_p|h_{pq}|$ and $\rho_q(\tilde h)=\sum_p|\tilde h_{pq}|$,

$$
M\rho_q(\tilde h)\le M(\rho_q(h)+4\epsilon)\le MK+4M\epsilon\le NK+K\le2NK=\Lambda_N, \tag{3}
$$

and similarly $M|\tilde h_{pp}|\le\Lambda_N$.

Round $t$ to the nearest dyadic in $2^{-v}\mathbb Z$, obtaining $\tilde t$. Then

$$
|\tilde t-t|\le \frac12\,2^{-v}<\frac g{256}. \tag{4}
$$

By (1), $|t|\le\Lambda_N$ and $g\le2\Lambda_N$; hence (4) gives

$$
|\tilde t|\le \Lambda_N+\frac{\Lambda_N}{128}=\frac{129}{128}\Lambda_N. \tag{5}
$$

Choose the selector length

$$
\ell=\max\{1,\lceil\log_2 M\rceil\},\qquad q_0=2^{-\ell},\qquad \sigma=Mq_0.
$$

Then $2^\ell\ge M$ and $2^\ell\le2M$, so

$$
\frac12\le\sigma\le1. \tag{6}
$$

The verifier uses an $\ell$-qubit side register in state $|+\rangle^{\otimes\ell}$. For each $i=0,\ldots,M-1$, identify $e_i$ with the $i$-th listed edge after zero-based renumbering, and define

$$
B^{(i)}_{\rm sel}
=
\left(\frac12+\frac{\tilde t}{\Gamma_N}\right)I_4-\frac{M}{\Gamma_N}\tilde h.
$$

For the idle selector strings define

$$
B_{\rm idle}=\frac12 I_4.
$$

All these matrices are symmetric and dyadic. Set

$$
R_{\rm coin}=2+r_\Gamma+\max\{u,v\},\qquad D_{\rm coin}=2^{R_{\rm coin}}.
$$

For an off-diagonal entry of $B^{(i)}_{\rm sel}$, $-\frac{M}{\Gamma_N}\tilde h_{pq}\ge0$, and

$$
D_{\rm coin}\left(-\frac{M}{\Gamma_N}\tilde h_{pq}\right)
=
-M\,2^{R_{\rm coin}-r_\Gamma}\tilde h_{pq}\in\mathbb Z
$$

because $\tilde h_{pq}\in2^{-u}\mathbb Z$ and $R_{\rm coin}-r_\Gamma-u=2+\max\{u,v\}-u\ge2$. The same calculation applies to the $\tilde t/\Gamma_N$ terms. For a diagonal entry,

$$
D_{\rm coin}\left(\frac12\right)=2^{R_{\rm coin}-1}
$$

is even since $R_{\rm coin}\ge2$, and the two fractional contributions are integers divisible by $2^{2}$, again because $R_{\rm coin}-r_\Gamma-v\ge2$ and $R_{\rm coin}-r_\Gamma-u\ge2$. Thus $D_{\rm coin}B_{pp}$ is even for every diagonal entry. The idle matrix also satisfies these conditions.

We next check nonnegativity and column sums. For off-diagonal entries nonnegativity was just shown. For a diagonal entry of $B^{(i)}_{\rm sel}$, using (3), (5), and $\Gamma_N\ge32\Lambda_N$,

$$
\left|\frac{\tilde t}{\Gamma_N}-\frac{M\tilde h_{pp}}{\Gamma_N}\right|
\le
\frac{|\tilde t|+\Lambda_N}{\Gamma_N}
\le
\frac{(129/128+1)\Lambda_N}{32\Lambda_N}
=
\frac{257}{4096}
<\frac12,
$$

so $0\le (B^{(i)}_{\rm sel})_{pp}\le1$. A column sum has the same form:

$$
\sum_p(B^{(i)}_{\rm sel})_{pq}
=
\frac12+\frac{\tilde t}{\Gamma_N}
-\frac{M}{\Gamma_N}\sum_p\tilde h_{pq},
$$

and $\left|M\sum_p\tilde h_{pq}\right|\le M\rho_q(\tilde h)\le\Lambda_N$ by (3). Hence every column sum also lies between $0$ and $1$. The idle matrix has entries $1/2$ on the diagonal and column sums $1/2$. Therefore the predecessor F007 applies to every selected $B^{(i)}_{\rm sel}$ and to $B_{\rm idle}$, with the common coin precision $R_{\rm coin}$.

Apply F007 once for each predicate $\chi_i(z)$ saying that the side register value $z\in\{0,\ldots,2^\ell-1\}$ equals $i$, and once for the predicate $\chi_{\rm idle}(z)$ saying $z\ge M$. Use the same witness and output registers for all these subcircuits; each subcircuit gets its own fresh F007 coin and clean computational ancillas. The predicates are disjoint and exhaustive, and F007's activated circuit is the identity outside its predicate. Thus, after compressing the side register $|+\rangle^{\otimes\ell}$ and all F007 ancillas, the final acceptance operator is the uniform convex combination of the individual acceptance operators:

$$
A_{\rm eff}
=
q_0\sum_{i=0}^{M-1}\frac{I+B^{(i)}_{\rm sel}}2
+
q_0(2^\ell-M)\frac{I+B_{\rm idle}}2.
$$

For a selected branch,

$$
\frac{I+B^{(i)}_{\rm sel}}2
=
\frac34 I+\frac{\tilde t}{2\Gamma_N}I-\frac{M}{2\Gamma_N}(\tilde h)_{e_i},
$$

while the idle branch equals $\frac34I$. Since $\sigma=Mq_0$,

$$
A_{\rm eff}
=
\frac34 I
+\frac{\sigma\tilde t}{2\Gamma_N}I
-\frac{\sigma}{2\Gamma_N}\tilde H. \tag{7}
$$

Here $\tilde H$ is lifted to the $W$-qubit witness space by tensoring with identity on unused qubits. Consequently

$$
\lambda_{\max}(A_{\rm eff})
=
\frac34+\frac{\sigma}{2\Gamma_N}\bigl(\tilde t-\lambda_{\min}(\tilde H)\bigr). \tag{8}
$$

We use the elementary Weyl bound: if $\|X-Y\|\le\delta$, then $|\lambda_{\min}(X)-\lambda_{\min}(Y)|\le\delta$. To see this, evaluate $Y$ on a unit ground vector of $X$ and vice versa. Applying it to (2) gives

$$
\left|\lambda_{\min}(\tilde H)-\lambda_{\min}(H_E)\right|\le\frac g{32}. \tag{9}
$$

On a YES input, $\lambda_{\min}(H_E)\le a$. Combining this with (9), (4), and $t-a=g/2$,

$$
\tilde t-\lambda_{\min}(\tilde H)
\ge
t-\frac g{256}-a-\frac g{32}
=
\frac{119}{256}g.
$$

Using (6), (8), the promise $g\ge1/Q(N)$, and $\sigma\ge1/2$,

$$
\lambda_{\max}(A_{\rm eff})
\ge
\frac34+\frac{119\sigma g}{512\Gamma_N}
\ge
\frac34+\frac{119}{1024Q(N)\Gamma_N}
>
\frac34+\frac{1}{16Q(N)\Gamma_N}
=
c_N.
$$

Thus a YES witness with acceptance at least $c_N$ exists. On a NO input, $\lambda_{\min}(H_E)\ge b$. Similarly,

$$
\tilde t-\lambda_{\min}(\tilde H)
\le
t+\frac g{256}-b+\frac g{32}
=
-\frac{119}{256}g.
$$

Therefore

$$
\lambda_{\max}(A_{\rm eff})
\le
\frac34-\frac{119\sigma g}{512\Gamma_N}
\le
\frac34-\frac{119g}{1024\Gamma_N}
\le
\frac34=s_N.
$$

Every NO witness has acceptance probability at most $s_N$. The forced and empty branches were checked above and obey the same thresholds.

It remains only to verify polynomial resources. The quantities $K$ and $Q$ are fixed rational data. The integers $r_\Gamma,u,v,\ell,R_{\rm coin}$ have bit length polynomial in $N$: $r_\Gamma=O(\log N)$, $\ell=O(\log N)$, and $u,v=O(N)$ from the bit length of the rational input even without using the promise (and $O(\log N)$ on promised inputs). The constructed $\tilde h,\tilde t,B^{(i)}_{\rm sel},B_{\rm idle}$ therefore have polynomially many bits. There are $M+1\le N+1$ activated F007 subcircuits, and each is produced in deterministic time polynomial in $R_{\rm coin}$ plus its bit length. Their total number of $|+\rangle$ coin, side, and clean computational ancillas is polynomial in $N$, all clean computational ancillas are returned to $|0\rangle$, and the witness length $W=\max\{N,2\}$ is polynomial. All comparisons and rational roundings are deterministic polynomial-time exact operations. Hence the circuit algorithm is polynomial time. The threshold algorithm is size-only and polynomial time as already shown. This proves $\operatorname{SIH}_2(h,Q)\in\mathsf{StoqMA}$ for every explicit rational $Q$.

Finally, under the hidden-promise reading of the problem statement, the inverse-polynomial gap is witnessed by one fixed real polynomial $P$ before the verifier algorithms are chosen. Choose an integer-coefficient polynomial $Q(X)=C(1+X)^d$ with $Q(z)\ge\max\{1,P(z)\}$ for all $z\ge0$; for instance take $d\ge\deg P$ and an integer $C>1+\sum_j|p_j|$. Since $n\le N$, every original promised instance with $b-a\ge1/P(n)$ also satisfies $b-a\ge1/Q(N)$. Hardwiring this rational $Q$ in the explicit construction proves the asserted containment under that convention. If one instead requires an effective presentation of the gap parameter, the explicit-$Q$ formulation above is the corresponding effective statement. The only cited project result is F007 (`a0fbb2e898653601`), used exactly as a reversible-circuit implementation primitive.
<!-- hyra:end-body -->
