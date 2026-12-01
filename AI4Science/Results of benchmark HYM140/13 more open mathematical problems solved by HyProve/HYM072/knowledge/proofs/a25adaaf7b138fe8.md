# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-a25adaaf7b138fe8)

<!-- hyra:body -->
Proof. Embed $V$ in $[m]$. For an edge $e=\{u,v\}$, write $\delta_e=e_u+e_v$. All weights below are Hamming weights of vectors over $\mathbb F_2$.

Sufficiency. Assume every component is a path or an isolated vertex. Order each nontrivial component as $v_0-\cdots-v_\ell$. Define columns of $B$ by

$$
B_{\*,v_0}=e_{v_0},\qquad
B_{\*,v_r}=e_{v_{r-1}}+e_{v_r}\quad(1\le r\le\ell).
$$

For an isolated vertex $w$, set $B_{\*,w}=e_w$, and for every padding label outside $V$ also set the corresponding column equal to its own coordinate vector. The matrix is block diagonal. In a path block, with rows and columns ordered $v_0,\ldots,v_\ell$, the displayed matrix has diagonal entries $1$ and zero entries below the diagonal, hence is invertible. Thus $B\in GL(m,\mathbb F_2)$.

For the edge $r$ from $v_{r-1}$ to $v_r$, the column definition gives $B^{-1}\delta_r=e_{v_r}$, so condition (1) holds. To check (2), the rows of the path block are

```math
B^Te_{v_0}=e_{v_0}+e_{v_1}\quad(\ell\ge1),

\qquad
B^Te_{v_j}=e_{v_j}+e_{v_{j+1}}\quad(0<j<\ell),
\qquad
B^Te_{v_\ell}=e_{v_\ell}.
```

Hence

$$
B^T\delta_r=
\begin{cases}
e_{v_0},&\ell=1,\ r=1,\\
e_{v_0}+e_{v_2},&\ell>1,\ r=1,\\
e_{v_{r-1}}+e_{v_{r+1}},&1<r<\ell,\\
e_{v_{\ell-1}},&\ell>1,\ r=\ell.
\end{cases}
$$

Every displayed vector has weight one or two.

Necessity. Suppose $B\in GL(m,\mathbb F_2)$ satisfies (1) and (2). For each edge $e$, choose $\ell(e)\in[m]$ with $B^{-1}\delta_e=e_{\ell(e)}$, equivalently $B_{\*,\ell(e)}=\delta_e$. Distinct edges give distinct $\ell(e)$, because $B$ has distinct columns.

First, $G$ is acyclic. If $e_1,\ldots,e_k$ are the distinct edges of a cycle, then

$$
\delta_{e_1}+\cdots+\delta_{e_k}=0.
$$

Applying $B^{-1}$ gives

$$
e_{\ell(e_1)}+\cdots+e_{\ell(e_k)}=0,
$$

although the $\ell(e_i)$ are distinct. This is impossible. Thus $G$ is a forest.

Consider a connected component $T$ of $G$. Let $R$ be the set of column indices not used by the edges of $T$ or by other components as edge columns; these are the remaining columns of $B$. For a remaining column $r=B_{\*,j}$ and an edge $e=\{u,v\}\subseteq T$, define

$$
\rho_j(e):=r_u+r_v\in\mathbb F_2 .
$$

For $e=\{u,v\}$ in the forest $T$,

$$
\delta_f\cdot\delta_e=
\begin{cases}
0,&f=e,\\
1,&f\neq e\text{ and }f\text{ shares an endpoint with }e,\\
0,&\text{otherwise}.
\end{cases}
$$

Therefore the edge-column coordinates of $B^T\delta_e$ contribute exactly

$$
a_e:=\deg_T(u)-1+\deg_T(v)-1=\deg_T(u)+\deg_T(v)-2
$$

ones, while the remaining-column coordinates contribute $\rho_j(e)$. Hence

$$
\operatorname{wt}(B^T\delta_e)
=
a_e+\#\{j\in R:\rho_j(e)=1\}\le2. \tag{*}
$$

In particular $a_e\le2$ for every edge.

Suppose $T$ is not a path. Since $T$ is a tree, some vertex has degree at least $3$. Choose a vertex $v$ of maximum degree $d\ge3$. For any neighbor $u$,

$$
a_{uv}=d+\deg_T(u)-2\le2,
$$

so $\deg_T(u)\le4-d$. If $d\ge4$, this is impossible because $\deg_T(u)\ge1$. Therefore $d=3$, and every neighbor of $v$ has degree $1$. Since $T$ is connected, this forces $T$ to be the four-vertex star $K_{1,3}$.

For $T=K_{1,3}$, each edge has $a_e=2$. Equation $(*)$ gives $\rho_j(e)=0$ for every remaining column $j$ and every one of the three edges. Thus every remaining column has constant restriction to $V(T)$. The edge columns of $T$ are the incidence vectors of a connected tree, so their span on $V(T)$ is the even-weight subspace of $\mathbb F_2^{V(T)}$. Since $|V(T)|=4$ is even, the constant all-one vector also lies in this span. Hence every column of $B$, restricted to $V(T)$, lies in a proper three-dimensional subspace of $\mathbb F_2^{V(T)}$. The restrictions of a spanning set of $\mathbb F_2^m$ must span $\mathbb F_2^{V(T)}$, contradicting invertibility of $B$. Hence no component with degree at least $3$ exists.

Every connected acyclic graph with maximum degree at most $2$ is a path or an isolated vertex. Therefore every component of $G$ is a path or isolated, completing the proof.
<!-- hyra:end-body -->
