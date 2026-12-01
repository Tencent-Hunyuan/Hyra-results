# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-1bf15cb36cb2be0f)

<!-- hyra:body -->
Proof. Choose the measurable, finite locally bounded representative of `gamma` allowed in the statement. By F016 (`e9a564eba8cc3c13`) the mild solution and positive-time level graphs are unchanged if another a.e. representative of the same class is chosen, so the definitions below are well defined for `gamma`.

Only two kinds of graph functions are used: this chosen `gamma`, which is measurable and locally bounded, and a comparison function `eta` that is globally `C^1`, hence measurable, and locally bounded. For either kind, F009 (`45b090d863b0605d`) gives a unique bounded mild solution `u^h`; for every positive time `u^h(t,.)` is `C^1`, `partial_Nu^h<0`, and the vertical limits are `1` and `0`. Hence `D^h=-partial_Nu^h>0` at every finite point and every level `0<lambda<1` has a unique `C^1` graph `X^h_lambda`. Strict decrease together with the vertical limits and the bound `0<=u^h<=1` also gives `0<u^h(t,x)<1` at every finite point.

Fix `lambda_0 in (0,1)` and `epsilon>0`. By F002 (`b150812e60e3a7d3`) applied to the chosen representative of `gamma` with `m=1`, there is a globally `C^1` function `eta` such that `eta=gamma` outside a transverse ball, `eta=o(|p|)` as `|p|->infinity`, and `Lip(eta)<=epsilon`. Because `eta=gamma` outside a ball and equality is pointwise outside that ball, `lim_{|p|->infty}grad eta(p)=0`; thus this `eta` is covered by hypothesis (R). The initial difference `u_0^eta-u_0^gamma` is supported in a compact transverse set and a bounded vertical interval, but this support fact is used only to interpret the hypothesis as a compact-modification condition.

Set `w=u^gamma-u^eta` and define

`rho(t):= sup_{p in R^n, 0<lambda<=lambda_0} [ sum_{i=1}^{n} |partial_i w(t,p,X^gamma_lambda(t,p))| + |partial_N w(t,p,X^gamma_lambda(t,p))| ] / D^gamma(t,p,X^gamma_lambda(t,p))`.

Hypothesis (R) says `rho(t)->0` as `t->infinity`; in particular `rho(t)<1` for all sufficiently large `t`.

Fix such a large `t`, a transverse point `p`, and `0<lambda<=lambda_0`. Put `z=X^gamma_lambda(t,p)`, `D=D^gamma(t,p,z)>0`, and `D_eta=D^eta(t,p,z)>0`. Since `w_N=u^gamma_N-u^eta_N=(-D)-(-D_eta)=D_eta-D`, the definition of `rho` gives

`|D_eta-D| = |partial_Nw(t,p,z)| <= rho(t)D`,

hence

`D_eta <= (1+rho(t))D`.   (1)

Let `mu:=u^eta(t,p,z)`. The strict-range observation gives `mu in (0,1)`, and uniqueness of the level height for `u^eta` gives `z=X^eta_mu(t,p)`. F012 (`ee0c485294c20a15`) applied to the globally Lipschitz datum `eta` yields

`|grad_{x'}X^eta_mu(t,p)| <= Lip(eta) <= epsilon`.

By F009's formula `partial_iX=-partial_iu/partial_Nu` and the identity `D_eta=-partial_Nu^eta`, this is the same as

`|grad_{x'}u^eta(t,p,z)| <= epsilon D_eta <= epsilon(1+rho(t))D`.   (2)

Also, by definition of `rho`,

`|grad_{x'}w(t,p,z)| <= sum_{i=1}^{n}|partial_iw(t,p,z)| <= rho(t)D`.   (3)

Since `u^gamma=u^eta+w`, F009's formula for `X^gamma` gives

`|grad_{x'}X^gamma_lambda(t,p)| = |grad_{x'}u^gamma(t,p,z)|/D`
`<= (|grad_{x'}u^eta(t,p,z)|+|grad_{x'}w(t,p,z)|)/D`
`<= epsilon(1+rho(t))+rho(t)`

using (2) and (3). Taking the supremum over `p` and `0<lambda<=lambda_0` and then the large-time limsup gives

`limsup_{t->infinity} sup_{p,0<lambda<=lambda_0}|grad_{x'}X^gamma_lambda(t,p)| <= epsilon`.

Since `epsilon>0` is arbitrary, the first displayed limit in the conclusion is zero for this `lambda_0`. As `lambda_0` was arbitrary, it holds for every `lambda_0 in (0,1)`.

Finally, F015 (`fdeeca0af26e36e3`) states that, under F009 for this subgraph datum, the first assertion for every `lambda_0 in (0,1)` implies

`lim_{t->infinity} sup_{x in R^N}|grad_{x'}u^gamma(t,x)|=0`.

Thus both conclusions follow. The proof did not use existence of a positive-speed front.
<!-- hyra:end-body -->
