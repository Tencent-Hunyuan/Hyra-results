# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-9faf9ff3c4db0af3)

<!-- hyra:body -->
We use the active facts F014 (`d897c17fd36fe99c`) and F015 (`19fb2ce85252beb0`). The first is the simultaneous least-squares routine with its Fourier-inversion and operation accounting; the second is the block-valued locator together with its cap-bank version. We do not use Cheraghchi--Lyu Theorem 15 as a premise.

First record the normalization identities needed throughout. For $\xi,\eta\in G$, character orthogonality gives

$$
N^{-1}\sum_{t\in G}\chi_{\eta-\xi}(t)=\mathbf 1_{\eta=\xi},
$$

because the sum factors coordinatewise as geometric sums modulo $2^a$. Hence, with the problem's forward normalization,

$$
\sum_{\xi\in G}x(\xi)\chi_\xi(t)
=N^{-1}\sum_{u\in G}X(u)\sum_{\xi\in G}\chi_\xi(t-u)=X(t).
$$

Likewise, if $c\in\mathbb C^G$ and $Y(t)=\sum_\xi c(\xi)\chi_\xi(t)$, then $\widehat Y=c$ and

$$
\mathbb E_{t\sim G}|Y(t)|^2
=N^{-1}\sum_{t\in G}\sum_{\xi,\eta}c(\xi)\overline{c(\eta)}\chi_{\xi-\eta}(t)
=\|c\|_2^2.
$$

These identities are the source of $b=Ax$, $b-A_SC_S=A(x-C_S)$, and the residual-mean computations below.

Fix $\tau\ge0$ satisfying the theorem's promise. Choose a support $S_s^\star$ minimizing $\sum_{\xi\notin S}|x(\xi)|^2$ among all $S\subseteq G$, $|S|\le s$; this is possible because there are finitely many supports. Put $w_s=x_{S_s^\star}$. Then $|S_s^\star|\le s$ and

$$
\|x_{G\setminus S_s^\star}\|_2^2=\sigma_s(x)_2^2\le s\tau^2.
$$

This avoids any undefined hard-thresholding operator. Let $\bar\sigma=\sqrt{s}\tau$ and $\Omega=\{\xi:|x(\xi)|>\tau/4\}$, the same sets used in F014. If $\tau=0$, the displayed norm equality gives $x=x_{S_s^\star}$, so $\Omega=\operatorname{supp}(x)$ has size at most $s$. If $\tau>0$, every $\xi\in\Omega\setminus S_s^\star$ satisfies $|x(\xi)|^2>\tau^2/16$, while the total squared mass outside $S_s^\star$ is at most $s\tau^2$; hence $|\Omega\setminus S_s^\star|<16s$ and therefore $|\Omega|<17s$. Also

$$
\|x_{G\setminus\Omega}\|_2^2
=\|x_{S_s^\star\setminus\Omega}\|_2^2+\|x_{(G\setminus S_s^\star)\setminus\Omega}\|_2^2
\le s\tau^2/16+s\tau^2=17\bar\sigma^2/16.
$$

These are exactly the support and tail facts needed by F014; they are deterministic and hold also in the zero-tail boundary.

We first describe the sparse decoder, used when $Q_0<N$; the full-query branch is treated at the end. The sampler has drawn the indexed least-squares set $U$, the $\Lambda$-bank of F015 with $\Lambda=K$ and $\gamma=\delta/\Lambda$, and the final estimation array $V$. The decoder receives $\tau$. It initializes one pointer to the beginning of every list in the $\Lambda$-bank. It uses F014's least-squares implementation on $U$: once, after reading the answers, it forms $b_r=X(u_r)/\sqrt{n_{\rm ls}}$ and stores $\|b\|_2$; for $S=\varnothing$ it sets $C_\varnothing=0$, $z_\varnothing=b$, and $M_\varnothing=2\|b\|_2+3b_{\rm ls}\bar\sigma$, and for nonempty $S$ with $|S|<17s$ it forms $A_S$, $A_S^*A_S$, $A_S^*b$, solves the exact system, forms $z_S=b-A_SC_S$ and $M_S=2\|z_S\|_2+3b_{\rm ls}\bar\sigma$, aborting exactly as F014 does on singularity. This invocation and accounting is precisely F014; in particular the $S=\varnothing$ case and every operation needed to return $C_S,z_S,M_S$ are included.

Set $S=\varnothing$, $C_S=0$, invoke this routine on $S$, and let $M=M_S$. If $M=0$, return $C_S$ and stop; otherwise set $T=M$, $T_{\min}=\tau/2$, and $\kappa_{\rm tot}=0$. Repeat the following. If $T\le0$, or $M^2<T^2$, or $T<T_{\min}$, or $\kappa_{\rm tot}+M^2/T^2>K$, abort and return zero. Otherwise accept $\kappa=M^2/T^2$, add it to $\kappa_{\rm tot}$, and run the locator on the residual $R(t)=X(t)-\sum_{f\in S}C_S(f)\chi_f(t)$ with norm bound $M$, threshold $T$, and the next entries of the preallocated $\Lambda$-bank, exactly as permitted by the cap-bank statement of F015. If the locator aborts, return zero. If it returns $L$, first test $|S\cup L|\ge17s$; if so abort before constructing any new columns. Otherwise set $S\leftarrow S\cup L$, invoke F014's routine on this new $S$, update $C_S$ and $M$, and if the routine aborts return zero. If $M=0$, return $C_S$. If $T=T_{\min}$, leave the loop. Otherwise update

$$
T\leftarrow\max\{T_{\min},\min\{T/2,M\}\}
$$

and continue. When the loop is left with $\tau>0$, perform final coefficient estimation on the current $S$ using $V$ as described below. When $\tau=0$, the analysis shows that the loop is left only by the equality $M=0$, so $V$ is never read after sampling.

We now analyze this loop on the event $E_{\rm ls}$ of F014 for the fixed threshold $\tau$ and on the event $E_{\rm loc}$ supplied by the cap-bank version of F015. F014 is valid for this fixed $\tau$: its sample locations $U$ are drawn from the statement's tau-free distribution, and its conclusion gives $\Pr(E_{\rm ls})\ge1-1/30$. F015 gives, for this adaptive caller with accepted ratios whose partial sums are at most $\Lambda=K$, that all accepted locator calls succeed with probability at least $1-\Lambda\gamma=1-\delta$. Since $U,V$ and the locator bank are mutually independent, these events can be intersected; $V$ is still fresh after all previous decoding.

Index the support before round $i$ by $S_i$, and write $C_i,M_i,T_i,\kappa_i$ for the corresponding quantities. Suppose $E_{\rm ls}$ holds and calls $1,\ldots,i-1$ succeeded. We prove by induction that

$$
S_i\subseteq\Omega,\quad T_i>0,\quad T_{\min}\le T_i\le M_i,\quad \|x-C_i\|_2\le M_i.
$$

For $i=1$, $S_1=\varnothing$, $T_1=M_1=M_\varnothing$, and F014 gives $\|x\|\le M_\varnothing$. If $M_\varnothing=0$ the algorithm already returned correctly; otherwise $T_1>0$. Also $T_{\min}=0$ if $\tau=0$, while if $\tau>0$, $M_\varnothing\ge3b_{\rm ls}\bar\sigma>\tau/2=T_{\min}$. For the induction step, acceptability will be shown below. Given that round $i$ is accepted and its locator succeeds, a newly returned frequency $f\notin S_i$ satisfies

$$
|x(f)|=|(x-C_i)(f)|>T_i/2\ge T_{\min}/2=\tau/4,
$$

so $f\in\Omega$. Hence $S_{i+1}\subseteq\Omega$. Since $|\Omega|<17s$, the support-size abort cannot occur. F014 then does not abort on $S_{i+1}$ and gives $\|x-C_{i+1}\|_2\le M_{i+1}$. If $M_{i+1}=0$, the algorithm returns $C_{i+1}=x$ on $E_{\rm ls}$. Otherwise $M_{i+1}\ge3b_{\rm ls}\bar\sigma>T_{\min}$ when $\tau>0$, and when $\tau=0$ we have $T_{\min}=0$ and $M_{i+1}>0$. The update therefore gives $T_{i+1}>0$ and $T_{\min}\le T_{i+1}\le M_{i+1}$.

It remains to prove the accepted-ratio bounds. For any $n$ such that round $n$ is reached and previous calls succeeded, the preceding paragraph applies for all $i\le n$. Also $T_i<T_{i-1}$ for $n\ge2$; for $2\le i\le n-1$, $T_i\le T_{i-1}/2$. Indeed, if the loop did not leave after round $i-1$, then $T_{i-1}>T_{\min}>0$ in the positive case (and $T_{i-1}>0=T_{\min}$ in the zero case), and the update implies the displayed alternatives.

For $f\in\Omega$, let $\ell_f\le n$ be the largest index with $f\notin S_i$. These missing rounds form a nonempty initial segment. If $\ell_f=1$, F014 with $S=\varnothing$ gives $|x(f)|\le M_1=T_1<2T_1$. If $\ell_f\ge2$, completeness of call $\ell_f-1$, together with $f\notin S_{\ell_f}$, gives $|x(f)|<T_{\ell_f-1}$, while F014 with $S_{\ell_f}$ gives $|x(f)|\le M_{\ell_f}$. Hence

$$
|x(f)|<2\min\{T_{\ell_f-1}/2,M_{\ell_f}\}\le2T_{\ell_f},
$$

and also $|x(f)|<T_{\ell_f-1}$. Consequently

$$
\sum_{i=1}^{\ell_f}\frac{|x(f)|^2}{T_i^2}
<4+\sum_{i=1}^{\ell_f-1}\frac{T_{\ell_f-1}^2}{T_i^2}
\le4+\sum_{j=0}^{\ell_f-2}4^{-j}<\frac{16}{3}.
$$

F014 gives, for every $i\le n$ and $S_i\subseteq\Omega$,

$$
M_i^2\le12\|x_{\Omega\setminus S_i}\|_2^2+50b_{\rm ls}^2\bar\sigma^2.
$$

Therefore

$$
\sum_{i=1}^n\kappa_i
\le12\sum_{f\in\Omega}\sum_{i=1}^{\ell_f}\frac{|x(f)|^2}{T_i^2}
+50b_{\rm ls}^2\bar\sigma^2\sum_{i=1}^nT_i^{-2}.
$$

The first term is $<64|\Omega|<1088s$. If $\tau=0$, the second term is zero. If $\tau>0$, all $T_i\ge T_{\min}>0$. Using the geometric decrease for $i\le n-1$ and $T_{n-1}\ge T_{\min}$,

$$
\sum_{i=1}^nT_i^{-2}
\le T_{\min}^{-2}\left(\sum_{i=1}^{n-1}4^{-(n-1-i)}+1\right)
<\frac7{3}T_{\min}^{-2}.
$$

Thus, uniformly in both cases,

$$
\sum_{i=1}^n\kappa_i
<1088s+\frac{350}{3}b_{\rm ls}^2\frac{s\tau^2}{T_{\min}^2}
=1088s+29750s=30838s<K.
$$

At every reached round, $\kappa_i\ge1$, $T_i\ge T_{\min}$, and the partial sum through that round is $<K$. Hence, on $E_{\rm ls}\cap E_{\rm loc}$, no abort caused by the ratio checks, threshold checks, support-size check, singular least-squares check, or locator internal check can occur. Because each $\kappa_i\ge1$, the partial-sum bound for every reached $n$ also forbids infinitely many rounds. For $\tau>0$, $M_i\ge3b_{\rm ls}\bar\sigma>0$, so the loop cannot leave by $M_i=0$; hence it leaves only when $T_i=T_{\min}$. For $\tau=0$, $T_{\min}=0<T_i$ at every reached round, so it cannot leave by the $T_i=T_{\min}$ test; since it cannot run forever, it must leave by $M=0$, and F014 then gives exact equality $C_S=x$. This proves the asserted zero-threshold behavior without any minimum-coefficient hypothesis.

Assume now $\tau>0$ and the loop has ended with final support $S\subseteq\Omega$ and $|S|<17s$. If $f\notin S$ but $|x(f)|\ge T_{\min}$, then before the last locator call $f$ was also outside the current support; completeness of that call would give $|x(f)|<T_{\min}$, a contradiction. Hence

$$
|x(f)|<T_{\min}=\tau/2\qquad(f\notin S).
$$

Using the minimizer $S_s^\star$, at most $s$ coordinates outside $S$ lie in $S_s^\star$, each now of magnitude $<\tau/2$, while the coordinates outside both $S$ and $S_s^\star$ have squared mass at most $\sigma_s(x)_2^2\le s\tau^2$. Thus

$$
\|x_{G\setminus S}\|_2^2< s\tau^2/4+s\tau^2=5\bar\sigma^2/4.
$$

Applying F014 again and absorbing $\Omega\setminus S\subseteq G\setminus S$,

$$
\|x-C_S\|_2^2\le M_S^2
\le12\|x_{G\setminus S}\|_2^2+50b_{\rm ls}^2\bar\sigma^2
\le(15+50b_{\rm ls}^2)\bar\sigma^2
\le64b_{\rm ls}^2\bar\sigma^2.
$$

For final coefficient estimation, define $r=x-C_S$ and $R(t)=\sum_\xi r(\xi)\chi_\xi(t)$; by the inversion identity this equals the residual time signal used by the algorithm. For a uniform $t$, $R(t)\overline{\chi_f(t)}$ has mean $r(f)$, and its second moment is at most $\|r\|_2^2\le64b_{\rm ls}^2s\tau^2$. For each $f\in S$ and each group $i$, let

$$
\mu_i(f)=v_{\rm est}^{-1}\sum_{j=1}^{v_{\rm est}}R(t_{i,j})\overline{\chi_f(t_{i,j})}.
$$

Each group mean has complex variance at most $64b_{\rm ls}^2s\tau^2/v_{\rm est}=\tau^2/256$.

Therefore Chebyshev applied to the real and imaginary parts gives, for each group,

$$
\Pr\left(|\Re(\mu_i(f)-r(f))|\ge\frac{\tau}{4\sqrt2}\right)\le\frac18,\quad
\Pr\left(|\Im(\mu_i(f)-r(f))|\ge\frac{\tau}{4\sqrt2}\right)\le\frac18.
$$

Let $r_{\rm est}=2q+1$ with $q=\lceil\log(17s/\delta)\rceil$. For one coordinate side, the median fails only if at least $q+1$ of $2q+1$ independent trials fail; since the sum of the upper binomial coefficients is $2^{2q}$, its failure probability is at most $2^{2q}(1/8)^{q+1}=2^{-q-3}\le\delta/(8\cdot17s)$. The same holds for the imaginary side. If both medians are within $\tau/(4\sqrt2)$ of the corresponding parts, the complex error has modulus $<\tau/4$. Hence each $f\in S$ has complex estimation failure at most $\delta/(4\cdot17s)$, and a union over $|S|<17s$ gives failure at most $\delta/4$ for all $f\in S$. On the complementary event, set $y(f)=C_S(f)+\lambda(f)$ for $f\in S$, where $\lambda(f)$ is the complex number formed from the two coordinatewise medians, and $y(f)=0$ outside $S$. Then for $f\in S$, $|x(f)-y(f)|<\tau/4$, while for $f\notin S$, $|x(f)|<\tau/2$. Thus $\|x-y\|_\infty<\tau/2$ and $|\operatorname{supp}(y)|<17s$. The probability of $E_{\rm ls}$ is at least $1-1/30$, the probability of $E_{\rm loc}$ is at least $1-\delta$, and, conditionally, final estimation fails with probability at most $\delta/4$. This proves the sparse-branch probability bound.

We now account for resources. The displayed counts give

$$
n_{\rm ls}=O(s\log s),\qquad r_{\rm est}v_{\rm est}=O(s\log(s/\delta)).
$$

Writing $L=\log(2s)+\log(2/\delta)$, the structured part of the cap bank costs

$$
\sum_{j=1}^n\sum_{r=1}^5\sum_{w\in W_{\Lambda'}}
\left\lceil\frac{2A_0\Lambda}{w}\right\rceil(3C_0w)
=O(\Lambda n\log\Lambda)
=O(s n\log s),
$$

because $\sum_{w\in W_{\Lambda'}}w<2\Lambda'\le4\Lambda$. Also $q_\Lambda^*=O(\log(\Lambda n/\gamma))=O(\log(sn/\delta))$, so $B_{\rm ver}=O(s\log(sn/\delta))$. Since $s<N$, $n=\log N\ge2$, and the latter term is $O(snL)$. Consequently $Q_0\le C_{\rm eng}s\log(2N)L^2$, after enlarging the absolute constant and squaring $L$ for safety. The sampler draws an indexed multiset and deletes duplicates only before querying, so the distinct-query count is at most $Q_0$. The branch is selected from $Q_0\ge N$ before any answer; either exactly $N=\min\{N,Q_0\}$ queries are made, or at most $Q_0=\min\{N,Q_0\}$ distinct queries are made.

Every character evaluation in the sparse branch can be implemented after precomputing $\omega^{2^j}$ and $\omega^{-2^j}$, $0\le j<a$, by repeated squaring; each evaluation then costs $O(a+d)=O(n)$ in the problem's model. Generating and indexing every sampled group element costs $O(n)$ per occurrence, hence $O(nQ_0)$ overall. The accepted locator calls have $\kappa_i\ge1$ and $\sum_i\kappa_i\le K$, so there are at most $K=O(s)$ calls and at most $K+1$ least-squares invocations, all on sets of size $<17s$. A least-squares invocation forms $n_{\rm ls}|S|$ character entries, $A_S^*A_S$, $A_S^*b$, a linear solve of dimension $|S|$, $z_S=b-A_SC_S$, $\|z_S\|_2$, and $M_S$; with $n_{\rm ls}=O(s\log s)$ and $|S|=O(s)$, each invocation costs $O(s^3n\log^2s)$ by direct matrix-operation accounting, while the stated F014 bound supplies the same polynomial guarantee uniformly. The one-time formation of $b$ and $\|b\|_2$ costs $O(n_{\rm ls})$, and the empty case is then $O(1)$ using the stored norm.

F015 states a fixed polynomial bound for a single locator call with parameters $(\kappa,n,\gamma^{-1})$; on every accepted call $\kappa\le\Lambda$, so the sum over at most $K$ calls is still a fixed polynomial in $s,n,\delta^{-1}$. To supply residual answers $R(t)=X(t)-\sum_{f\in S}C_S(f)\chi_f(t)$ to each locator batch, we use fewer than $17s$ retained coefficients per occurrence; because the batches read by different calls are disjoint portions of the bank, the total extra cost is $O(snQ_{\rm loc})$, polynomial in $s,n,\delta^{-1}$. Returned lists are scanned against fewer than $17s$ retained frequencies before any new columns are formed; this costs $O(sn)$ per returned group element and, summed over the calls controlled by F015's operation bound, is still polynomial. The same residual computation and scan of all $|S|$ coefficients for each of the $r_{\rm est}v_{\rm est}$ final samples cost $O(sn\,r_{\rm est}v_{\rm est})$; the final medians cost $O(|S|r_{\rm est}\log r_{\rm est})$, and returning the sparse output costs $O(sn)$. All these terms are bounded by a fixed polynomial in $s,n,\delta^{-1}$.

It remains to treat the full branch. If $Q_0\ge N$, query every group element once. Radix-2 transforms along the $d$ coordinates compute $x$ exactly: for each coordinate, there are $N/2^a$ lines of length $2^a$, and the standard butterfly recurrence uses $O(a2^a)$ exact operations per line; over all $d$ coordinates this is $O(Nad)=O(Nn)$. Enumeration and scaling by $N^{-1}$ add $O(Nn)$. The output is $y=x_{\{\xi:|x(\xi)|>\tau/2\}}$. For $\tau=0$, this is $x$, whose support has size at most $s$. For $\tau>0$, the deterministic support argument at the start gives $|\{\xi:|x(\xi)|>\tau/2\}|<5s<17s$, and outside that set every coefficient has modulus at most $\tau/2$. Thus the full branch has deterministic success. For runtime, $Q_0\le C_{\rm eng}s\log(2N)L^2$ and $Q_0\ge N$. Since $N\ge4$, $\log(2N)\le2\sqrt N$, so

$$
\sqrt N\le2C_{\rm eng}sL^2,\qquad N\le4C_{\rm eng}^2s^2L^4.
$$

Thus the full-FFT work $O(Nn)$ is also bounded by a fixed polynomial in $s$ and $L$, hence by a fixed polynomial in $s,\log N,\delta^{-1}$. Combining the two branches gives the asserted every-execution query and operation bounds.

Finally, the sampling formulas contain $s,N,\delta$ only. For each fixed $\tau$, the proof conditions on $E_{\rm ls}$ for that $\tau$ and on the cap-bank event of F015; no sample location or sample count changes with $\tau$. The decoder uses $\tau$ only through $T_{\min}$, $\bar\sigma$, and the interpretation of F014's fixed-threshold conclusion. Therefore the displayed sampler is one tau-free indexed distribution with a decoder receiving $\tau$ afterward. For a threshold chosen by independent earlier randomness the same bound holds conditionally; for several thresholds one uses independent copies of this distribution. This completes the proof.

<!-- hyra:end-body -->
