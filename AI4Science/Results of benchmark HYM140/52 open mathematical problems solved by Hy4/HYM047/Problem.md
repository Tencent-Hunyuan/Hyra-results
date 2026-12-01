# 47. Finite representation counts with no uniform bound

## Problem

Let $x=(x_n)_{n\ge1}$ be a sequence of positive real numbers with $\sum_{n=1}^\infty x_n<\infty$. Define its achievement set and representation-count function by

$$
E(x)=\left\{\sum_{n=1}^{\infty}\varepsilon_nx_n:
\varepsilon_n\in\{0,1\}\right\},
$$

$$
F_x(t)=\#\left\{\varepsilon\in\{0,1\}^{\mathbb N}:
\sum_{n=1}^{\infty}\varepsilon_nx_n=t\right\},\qquad t\in E(x).
$$

Does there exist such a sequence $x$ for which

$$
F_x(t)<\infty\quad\text{for every }t\in E(x),
\qquad
\sup_{t\in E(x)}F_x(t)=\infty?
$$

Thus every subsum must have finitely many representations, while these finite counts are unbounded. Both countably infinite and continuum-sized sets of representations are excluded.

## Source

Szymon Głąb and Jacek Marchwicki, *Cardinal functions of purely atomic measures*, **arXiv:1911.01206v1**, **Problem 2.12, PDF p. 7**. Published in **Results in Mathematics 75 (2020), Article 141**.

Restated in Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets — current results and open problems*, **arXiv:2512.17285v1**, **Problem 30, PDF p. 11**.

[Original Problem 2.12 (PDF, p. 7)](https://arxiv.org/pdf/1911.01206v1#page=7) · [Survey Problem 30 (PDF, p. 11)](https://arxiv.org/pdf/2512.17285v1#page=11)
