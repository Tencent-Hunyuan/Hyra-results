# HYM004 · Minimum modulus 6 and maximum modulus 168

*HY4*

## Problem

A covering system is a finite family of residue classes

$$
a_i+m_i\mathbb Z,\qquad 1\le i\le r,
$$

whose union is $\mathbb Z$, where the moduli $m_i$ are positive integers. It is distinct if the moduli are pairwise distinct.

Prove or disprove that every distinct covering system with smallest modulus $6$ has largest modulus at least $168$.

## Solution

The assertion is false.

The inequality $M\ge 168$ for distinct covering systems with least modulus $6$ was stated as a conjecture by Jonah Klein, *On a conjecture of Krukenberg and a problem of Dalton and Trifonov*, **INTEGERS** 26 (2026), A38, arXiv:2508.18062. Earlier work of Krukenberg, Dalton--Trifonov, and Klein proves the analogous sharp lower bounds for least moduli $2,3,4,5$. No external theorem is used in the proof below; the construction is an explicit finite counterexample. The finite verification is supplied as a short deterministic checker.

Write $(a,m)$ for the residue class $a+m\mathbb Z$. Consider the following $59$ classes:

$$
\begin{aligned}
\mathcal C=\{&
(0,6),(1,7),(5,8),(4,9),(2,10),(8,11),(3,12),(3,14),(8,15),(9,16),\\
&(10,18),(16,20),(5,21),(3,22),(20,24),(21,25),(16,27),(23,28),(14,30),(17,32),\\
&(16,33),(11,35),(19,36),(7,40),(35,42),(15,44),(43,45),(17,48),(26,50),(34,54),\\
&(54,55),(11,56),(50,60),(34,63),(61,66),(39,70),(1,72),(41,75),(7,77),(55,80),\\
&(83,84),(75,88),(70,90),(33,96),(34,99),(6,100),(70,105),(106,108),(9,110),(95,112),\\
&(80,120),(61,126),(79,132),(79,135),(91,140),(97,144),(86,150),(77,154),(142,165)
\}.
\end{aligned}
$$

The moduli displayed here are strictly increasing. Hence they are pairwise distinct, the smallest modulus is $6$, and the largest modulus is $165<168$.

It remains only to verify that these classes cover all integers. Since the list contains moduli $32$, $27$, $25$, $7$, and $11$, and no larger prime powers or primes occur, their least common multiple is

$$
L=2^5\cdot 3^3\cdot 5^2\cdot 7\cdot 11=1{,}663{,}200.
$$

Every residue class in $\mathcal C$ is periodic modulo $L$. Therefore $\mathcal C$ covers $\mathbb Z$ if and only if it covers all residue classes $0,1,\dots,L-1$.

Here is a direct, deterministic checker for exactly those $L$ residues. It does no search and uses only the displayed data.

```python
from math import gcd

pairs = [
    (0,6),(1,7),(5,8),(4,9),(2,10),(8,11),(3,12),(3,14),(8,15),(9,16),
    (10,18),(16,20),(5,21),(3,22),(20,24),(21,25),(16,27),(23,28),(14,30),(17,32),
    (16,33),(11,35),(19,36),(7,40),(35,42),(15,44),(43,45),(17,48),(26,50),(34,54),
    (54,55),(11,56),(50,60),(34,63),(61,66),(39,70),(1,72),(41,75),(7,77),(55,80),
    (83,84),(75,88),(70,90),(33,96),(34,99),(6,100),(70,105),(106,108),(9,110),(95,112),
    (80,120),(61,126),(79,132),(79,135),(91,140),(97,144),(86,150),(77,154),(142,165),
]

assert len(pairs) == len({m for a,m in pairs})

L = 1
for a,m in pairs:
    L = L // gcd(L,m) * m

covered = bytearray(L)
for a,m in pairs:
    for n in range(a % m, L, m):
        covered[n] = 1

missing = [n for n,v in enumerate(covered) if not v]
print(len(pairs), L, min(m for a,m in pairs), max(m for a,m in pairs), len(missing))
assert not missing
```

All $1{,}663{,}200$ residues are covered. Consequently $\mathcal C$ covers $\mathbb Z$.

Therefore there exists a distinct covering system with smallest modulus $6$ and largest modulus $165$. Since $165<168$, the claimed universal lower bound $168$ is false.

## Source

Jonah Klein, *On a Conjecture of Krukenberg and a Problem of Dalton and Trifonov*, **Integers 26 (2026), A38**, Conjecture 1, p. 2.

[Journal volume (A38)](https://math.colgate.edu/~integers/vol26.html) · [arXiv:2508.18062](https://arxiv.org/abs/2508.18062)
