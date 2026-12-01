# 2. Log-balancedness of a Catalan–Fibonacci convolution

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

## Source

Krzysztof Kowitz and Feng-Zhen Zhao, *The Log-Balancedness of the Sequences for the Product of Fibonacci and Some Combinatorial Numbers*, **Journal of Integer Sequences 29 (2026), Article 26.5.8**, §4, “Concluding remarks,” the unnumbered conjecture for the Catalan–Fibonacci convolution sequence.

[Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.html) · [PDF](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf)
