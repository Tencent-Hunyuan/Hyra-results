# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-8e12c1f2e1a840fa)

<!-- hyra:body -->
Audited current file `knowledge/notes/entry-4e7d88b1ee370da7-2.md`.

Correct inventories:
- Degree $23$: $p$, $a+d$, $b+c$. No $\mathcal P'$ at 23 by construction; no other defining pair below 24.
- Pure vectors below degree $38$: degrees $8,9,14,15,16,18,23,24,27,28,30,32,36$. Degree $22$ is not pure.
- Non-singleton pure fibres below degree $38$, apart from excluded 23: 24: $3a,b+d$; 30: $2d,2a+c$; 32: $4a,p+b,a+b+d,2b+c$; 36: $4b,a+2c$.
- Degree $31$: $p+a,a+b+c,2a+d$.
- Degree $37$: $p+c,b+2c,a+c+d$.
- Four-letter vectors at weights 24--37: $4a$ (32), $3a+b$ (33), $2a+2b$ (34), $a+3b$ (35), $4b$ (36); any replacement of an $a$ by $c,d,p$ or a $b$ by $c,d,p$ raises the degree beyond 37. Thus the low-weight table can be made exhaustive without the false “at most three letters” sentence.

Elementary-move principle: every defining relation is homogeneous, so a one-step move inside degree $n$ is either a generator of degree $n$ or a translate by a nonzero vector of degree $n-m$. Since the minimum positive degree is 8, differences 1,5,6,7 are impossible and 13 is impossible because it is neither a generator degree nor a sum of at least two generator degrees ($8+?=13$ needs 5, $9+?=13$ needs 4). This supports the isolation claims at degrees 31 and 37.

Endomorphism proof rechecked as described in the body: the relations $9a\sim8b$, $14a\sim8c$, $15a\sim8d$, $8p\sim23a$ belong to $\Lambda$; image degrees therefore satisfy the four equations and force the common scalar $r$. For $r\ge2$, pure-target representatives have degrees not equal to 23, so $\mathcal P'$ gives a uniform power. For $r=1$, the only nonfixed generator candidate is $p$ in one of the three degree-23 classes, and the extra relations give the checked contradictions for $x=a+d$ and $y=b+c$. Thus I found no fatal defect; only proof-text corrections.
<!-- hyra:end-body -->
