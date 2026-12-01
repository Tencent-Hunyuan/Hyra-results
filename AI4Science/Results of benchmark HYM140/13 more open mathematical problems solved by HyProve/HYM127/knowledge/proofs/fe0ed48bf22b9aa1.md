# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-fe0ed48bf22b9aa1)

<!-- hyra:body -->
Proof. The active fact with internal ID `834a6de14eb0ab53` states the following implication. Define, for integers $q\ge1$, $k\ge2$, $R\ge1$, the depth-$R$ full-incidence exploration distribution and its finite type set exactly as in that fact: the root constraint occurrence is uniform on $[m]$, each child word $u\ell\in [k]^{<R}$ selects uniformly among the constraint occurrences incident to the $\ell$-th variable of the parent occurrence, repetitions are allowed, choices at the same depth are independent, and the type records the rooted ordered isomorphism class together with, on each distinct sampled occurrence $j$, the label $(f_j,\{w:j(w)=j\})$. If the hypothesis called $H_E$ in that fact holds, namely that for every fixed $q\ge2$, $k\ge2$, $R\ge1$, $c\ge1$, finite nonempty predicate family $\Gamma$, and $\delta>0$ there is an $O_{q,k,R,\Gamma,c,\delta}(\log n)$-bit one-pass estimator of this full-incidence type law, knowing $n$ but not $m$, with $\ell_1$-error at most $\delta$ and success probability at least $2/3$, then the asserted original streaming conclusion follows for every fixed positive $q,k$, every finite $\Gamma$ (including the empty family), every $c\ge1$, and every $\varepsilon\in(0,1/2)$.

It therefore remains only to verify that hypothesis $H_E$. Fix arbitrary parameters $q_0\ge2$, $k_0\ge2$, $R\ge1$, $c_0\ge1$, finite nonempty $\Gamma_0\subseteq\{f:[q_0]^{k_0}\to\{0,1\}\}$, and $\delta>0$. Apply the active fact with internal ID `0334d6c44c3cadbc` to these parameters. That fact supplies a randomized one-pass algorithm for uniformly randomly ordered streams, depending on and knowing $q_0,k_0,R,\Gamma_0,c_0,\delta,n$ but not on $m$, for all legal instances with $n\ge2$, $1\le m\le n^{c_0}$, repeated constraint occurrences allowed and distinct variables inside each constraint. It uses

$$
O_{q_0,k_0,R,|\Gamma_0|,c_0,\delta}(\log n)
$$

bits at all times, including counters, reservoir positions and stored random seeds, and outputs a vector $\widehat p$ with

$$
\Pr_{\mathrm{order},\mathrm{seeds}}\!\left[
\left\|\widehat p-\operatorname{FExp}^{\mathrm{full}}_{R,\Gamma_0}(I)\right\|_1\le\delta
\right]\ge\frac23 .
$$

The exploration process and full-incidence type used in `0334d6c44c3cadbc` are the same convention as the $H_E$ convention in `834a6de14eb0ab53\): the word set is \([k_0]^{<R}\); the root is uniform on labeled occurrences; each child is chosen uniformly and independently among occurrences incident to the parent coordinate variable; already sampled occurrences may be selected again; the sampled subhypergraph has edge set indexed by the sampled words with all endpoints included; and each distinct sampled occurrence \(j\) carries the edge label \((f_j,A_T(j))\), where \(A_T(j)\) is the set of words that chose \(j\), inside the rooted ordered isomorphism type. Thus the algorithm just obtained is a valid \(H_E\)-algorithm in the sense required by `834a6de14eb0ab53`, except that its displayed storage bound mentions $|\Gamma_0|$. Since $\Gamma_0$ is a fixed finite object in the parameter list, the map $(q_0,k_0,R,\Gamma_0,c_0,\delta)\mapsto |\Gamma_0|$ is a well-defined function of those fixed parameters; if the storage is at most $C(q_0,k_0,R,|\Gamma_0|,c_0,\delta)\log n$, it is also at most $C'(q_0,k_0,R,\Gamma_0,c_0,\delta)\log n$ with $C'(q_0,k_0,R,\Gamma_0,c_0,\delta):=C(q_0,k_0,R,|\Gamma_0|,c_0,\delta)$. Hence the required $O_{q_0,k_0,R,\Gamma_0,c_0,\delta}(\log n)$ bound holds.

The parameters fixed in the preceding paragraph were arbitrary within the range demanded by $H_E$, so $H_E$ holds globally. Applying `834a6de14eb0ab53` with the fixed parameters $q,k,\Gamma,c,\varepsilon$ from the statement gives the required one-pass random-order streaming algorithm, the required $O_{q,k,\Gamma,c,\varepsilon}(\log n)$-bit bound including all counters and stored random seeds, and the error guarantee

$$
\Pr_{\mathrm{order},\mathrm{coins}}\!\left[|Z-\operatorname{BLP}(I)|\le\varepsilon\right]\ge\frac23
$$

for every legal instance. This proves the theorem.
<!-- hyra:end-body -->
