# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f18ed7ed24e4b1f8)

<!-- hyra:body -->
Detailed audit record (text-only; no computation):

F005, revision 1.
Setup: $P=\mathbb N_0^k\setminus\{0\}$ with $k\ge1$, $a_i>0$, $\gcd(a_i)=1$. The quotient of the nonunital free commutative semigroup remains an ordinary semigroup; finite generation by $g_i=[e_i]$ uses nonempty sums because $u\neq0$. Since $\sim\subseteq\operatorname{Eq}_a$, degree descends and is positive on every class. If $[u]$ is idempotent then $d([2u])=d([u])$ gives $2d(u)=d(u)$, impossible. An identity would be idempotent, so no identity is introduced.

Definition of $\Theta_a$: the proof uses the statement's strong definition. The generator set includes all pairs $(u,v)$ with $u,v\in P$, equal degree, and common degree in $H$. Thus at degree $a_i a_j$, the pure vectors $a_i e_j$ and $a_j e_i$ form a defining pair. At degree $r a_i$, the pair $(m_i,r e_i)$ is a defining pair regardless of whether $m_i$ is pure.

Endomorphism classification: pick $m_i\in P$ with $\varphi(g_i)=[m_i]$; set $D_i=d(m_i)>0$. Applying $\varphi$ to $[a_i e_j]=[a_j e_i]$ gives $[a_i m_j]=[a_j m_i]$, and degrees give $a_iD_j=a_jD_i$. With $i=1$, $D_j=(D_1/a_1)a_j$ for all $j$; for $k=1$, $\gcd(a_1)=1$ gives $a_1=1$ and $D_1$ is already integral. Reducing $q=D_1/a_1=r/s$, integrality of $D_i=qa_i$ forces $s\mid a_i$ for every $i$, so $s=1$. Hence $q=r>0$. For every $i$, $(m_i,r e_i)\in\Theta_a$ by the strong definition, hence $\varphi(g_i)=r g_i$ uniformly. For $u\in P$, $\varphi(\sum_i u_i g_i)=\sum_i u_i r g_i=[r u]$ by associativity and commutativity for the nonempty multiset of factors. No cancellation or separativity inference is made.

F015, revision 1.
Predecessor: F010's hypotheses are exactly those of F015: nonempty finitely generated commutative, no idempotent, Lesokhin. F010 supplies positive grading and, for every positive grading, $x^{g(y)}=y^{g(x)}$. F015 fixes any positive $\ell$ and any finite generating set. Since elements are nonempty products, $D=\gcd\ell(s_i)$ divides every $\ell(x)$, so $a=\ell/D$ is positive and $\gcd(a_i)=1$. The $k=0$ case cannot occur for a nonempty nonunital finitely generated semigroup under the project's definition.

Relation lattice: $\pi:P\to S$ is surjective and $S\cong P/\!\sim$. Equal images imply equal $a$-grade, so $L\subseteq\ker\omega$. F010 for $a=\ell/D$ yields $s_i^{a_j}=s_j^{a_i}$, with positive exponents, so $a_j e_i-a_i e_j\in L$. Let $M$ be their subgroup. For Bezout $b$ with $\sum b_ja_j=1$, $e_i-a_ib=\sum_j b_j(a_j e_i-a_i e_j)\in M$. If $z\in\ker\omega$, then $z=\sum_i z_i(e_i-a_ib)+(\sum_i z_ia_i)b\in M$. Thus $M=\ker\omega\subseteq L$, and $L\subseteq\ker\omega$ gives equality. Negative Bezout coefficients are harmless because $L,M\le\mathbb Z^k$; no zero word is inserted in $P$.

Universal group: $\eta(\pi(u))=u+L$ is well-defined and additive for $u,v\in P$, with $u+v\in P$. For any abelian group $A$ and additive $f:S\to A$, $F(e_i)=f(s_i)$ defines $F:\mathbb Z^k\to A$. For any relation $u\sim v$, additivity of $f$ on the nonempty products represented by $u$ and $v$ gives $F(u)=F(v)$, so $L\subseteq\ker F$. Factoring gives existence, and $\eta(s_i)=e_i+L$ gives uniqueness. This is the correct universal property in the nonunital category and does not require adjoining $0$ to $S$. Since $\omega$ is surjective by gcd one and $\ker\omega=L$, $\mathcal G(S)\cong\mathbb Z$.

Buffering: equal $\ell$-grade is equal $a$-grade. Choose $u,v\in P$ with $x=\pi(u)$, $y=\pi(v)$. Then $u-v\in L$. Write it as $\sum_t(p^{(t)}-q^{(t)})$, reversing and repeating defining relation differences for negative or larger integer coefficients. If $u=v$, choose one trivial pair $e_1,e_1$, so the number of terms is positive. Then $P_0=\sum_t p^{(t)}$ and $Q_0=\sum_t q^{(t)}$ lie in $P$, $\pi(P_0)=\pi(Q_0)$ by multiplying the finitely many nonempty relations, and $u+Q_0=P_0+v$. With $c=\pi(Q_0)$, $xc=\pi(u+Q_0)=\pi(P_0+v)=\pi(Q_0+v)=yc$. No cancellation from $xc=yc$ to $x=y$ is used.

Scope check: the displayed F015 statement explicitly says only that for equal-grade $x,y$ there exists a context $c$ with $xc=yc$, and explicitly disclaims injectivity and cancellativity. It does not assert a single context for all pairs in a fibre, eventual total-fibre collapse, bounded support, or equality of $x$ and $y$. The title is navigation shorthand and was not used as a mathematical premise.

Current strategy note: the written TASK cites O001 revision 10 and R010 revision 2; during this round I first read O001 revision 11 and R010 revision 3, then after the audit creation checked the now-current O001 revision 12 and R010 revision 4. R010 revision 4 still assigns high to F005/F015 audits and requests reassessment after that audit feedback. These strategy entries continue to keep F005 as a proper subclass and prohibit reading F015 as eventual fibre collapse; F033 refutes C017 and F035 refutes the indecomposable-only $r=1$ reduction, so no C017 or closed audit lane was restarted.
<!-- hyra:end-body -->
