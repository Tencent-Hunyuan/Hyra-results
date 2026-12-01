# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-9c7a2cdd4da8a81e)

<!-- hyra:body -->
Let $G\subseteq S$ be any generating set in the stated nonunital sense, so every element of $S$ is a product $g_1\cdots g_n$ with $n\ge1$ and $g_i\in G$. If $x\in I(S)$, choose such an expression for $x$. If $n\ge2$, then $x=g_1(g_2\cdots g_n)$, and both factors lie in $S$ because $g_2\cdots g_n$ is again a nonempty product from $G$. This contradicts $x\in I(S)$. Hence $n=1$, so $x\in G$. Therefore $I(S)\subseteq G$ for every nonempty-product generating set $G$. Taking the finite generating set given by hypothesis proves that $I(S)$ is finite.

Next, $\omega(S)$ is a nonempty subset of $\mathbb N_{>0}$, so it has a least element. Let $x_0\in S$ have that least value. If $x_0=yz$ with $y,z\in S$, then $\omega(x_0)=\omega(y)+\omega(z)$, and both summands are positive, so $\omega(y)<\omega(x_0)$ and $\omega(z)<\omega(x_0)$, contradicting minimality. Thus $x_0\in I(S)$, so $I(S)\neq\varnothing$.

We prove by strong induction on $n\in\mathbb N_{>0}$ that every $x\in S$ with $\omega(x)=n$ is a nonempty finite product of elements of $I(S)$. Fix $n$ and assume the assertion for all positive degrees $<n$. Let $\omega(x)=n$. If $x\in I(S)$, then $x$ is such a product of length one. If $x\notin I(S)$, write $x=yz$ with $y,z\in S$. Then $\omega(y),\omega(z)\in\mathbb N_{>0}$ and $\omega(y)+\omega(z)=n$, so $\omega(y)<n$ and $\omega(z)<n$. By the induction hypothesis, $y$ and $z$ are nonempty finite products of elements of $I(S)$; concatenating those two nonempty products exhibits $x=yz$ as a nonempty finite product of elements of $I(S)$. This completes the induction. Hence $I(S)$ generates $S$.

Since $I(S)$ itself generates $S$, and every generating set $G$ contains $I(S)$, $I(S)$ is the unique inclusion-minimal generating set in the nonunital sense.

For invariance, let $\psi:S\to T$ be an isomorphism of semigroups and let $I(T)$ be defined in the same way. If $x\in I(S)$ and $\psi(x)=uv$ with $u,v\in T$, then $x=\psi^{-1}(u)\psi^{-1}(v)$, contradicting $x\in I(S)$. Thus $\psi(I(S))\subseteq I(T)$. Applying the same argument to $\psi^{-1}$ gives equality. In particular the finite generating set $I(S)$ depends only on the isomorphism class of $S$.

Finally, enumerate $I(S)=\{i_1,\ldots,i_k\}$. We already proved $k\ge1$. For $u=(u_1,\ldots,u_k)\in\mathbb N_0^k\setminus\{0\}$, define $\pi(u)$ to be the product of a finite sequence containing $u_j$ copies of $i_j$ for each $j$. The sequence is nonempty because $u\neq0$, and commutativity makes the product independent of its order, so $\pi$ is well defined.

We verify that $\pi$ is a semigroup homomorphism. Let $u,v\in\mathbb N_0^k\setminus\{0\}$. Then $u+v\neq0$. Choose finite sequences $A$ and $B$ with multiplicities $u$ and $v$, respectively; both are nonempty. The concatenation $AB$ has multiplicities $u+v$. Hence, using the definition of $\pi$, associativity, and the already established order-independence,

$$
\pi(u+v)=\prod(AB)=\Bigl(\prod A\Bigr)\Bigl(\prod B\Bigr)=\pi(u)\pi(v).
$$

Thus $\pi$ preserves addition as multiplication. The preceding generation statement says exactly that $\pi$ is surjective, and the definition gives $\pi(e_j)=i_j$.
<!-- hyra:end-body -->
