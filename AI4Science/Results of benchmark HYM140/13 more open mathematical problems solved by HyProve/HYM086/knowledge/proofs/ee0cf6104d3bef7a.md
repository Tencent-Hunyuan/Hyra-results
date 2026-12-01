# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-ee0cf6104d3bef7a)

<!-- hyra:body -->
Proof. Put $\alpha_0=z_0'(0)>0$. Until uniqueness is established, $(Z_h,R_h)$ denotes any chosen Caratheodory solution with $Z_h(0)=0$, $R_h(0)=\Phi(\alpha_0+h)$.

For $0\le h\le1$ all chosen solutions obey a uniform a-priori bound. For such $h$, set $F:=\varepsilon\|f\|_\infty$ and $A_1:=(\alpha_0+1)^2$. If $M(x)=1+\sup_{[0,x]}|Z_h|$, then for every $t\le x$ in the interval of existence,

$$
|R_h(t)|\le A_1+F+\lambda\int_0^tM(s)^2\,ds\le A_1+F+\lambda M(t)^2,
$$

because $M$ is nondecreasing and $t\le1$. Hence $|Z_h'(t)|=\sqrt{|R_h(t)|}\le C(1+M(t))$, and

$$
M(x)\le1+\int_0^xC(1+M(t))\,dt.
$$

Gronwall gives a constant $C_0$, independent of $h\in[0,1]$ and of the chosen solution, with $\sup|Z_h|\le C_0$ on its interval of existence. Then $\sup|R_h|\le A_1+F+\lambda C_0^2$. Since the vector field is continuous in $(Z,R)$ and measurable in $x$, Caratheodory's theorem gives local solutions; the displayed bound prevents blow-up before $x=1$. Thus chosen solutions exist on $[0,1]$, and there is $M_0<\infty$ such that

$$
|Z_h(x)|+|R_h(x)|\le M_0\qquad(0\le h\le1,\ 0\le x\le1).
\tag{AP}
$$

In particular the family is uniformly bounded and $R_h'$ is uniformly bounded, hence subsequences are compact in $C^1([0,1])\times C([0,1])$.

We shall use the following comparison fact. Suppose two bounded solutions have the same data $(Z(x_0),R(x_0))$ and both satisfy $R_i'\le-m_0<0$ a.e. on $[x_0,x_1]$. Then they agree on $[x_0,x_1]$. If the common initial flux is negative, the derivative bound keeps both fluxes negative and ordinary uniqueness applies because $\Theta$ is $C^1$ away from $0$. If it is zero, both fluxes satisfy $R_i(x)\le-m_0(x-x_0)$ for $x>x_0$. If it is positive, ordinary uniqueness applies as long as both fluxes are positive. If one has a first zero before the other, equality up to the earlier zero forces both fluxes to vanish there, contradiction; hence the first zero $\tau$ is common and the states agree there. For $x>\tau$, again $R_i(x)\le-m_0(x-\tau)<0$. In the cases with common zero at $\tau$ (including $\tau=x_0$ in the zero-initial-flux case), write $D=Z_1-Z_2$, $E=R_1-R_2$. Then

$$
D'=AE,\qquad E'=-\lambda BD,
$$

where for $p=3$

$$
0\le A\le\sqrt2(|R_1|+|R_2|)^{-1/2}\le C(x-\tau)^{-1/2},\qquad
|B|\le|Z_1|+|Z_2|\le C.
$$

Here arbitrary values may be assigned to $A,B$ when the denominator in their defining quotients vanishes. Since $D(\tau)=E(\tau)=0$ and $C((x-\tau)^{-1/2}+1)\in L^1$, Gronwall gives $D=E=0$. This proves the comparison fact.

First prove uniqueness for $h=0$. Let $(Z,R)$ be any $h=0$ solution. On $[0,a_-]$, $R_0\ge\sigma>0$, so ordinary uniqueness gives $(Z,R)=(z_0,R_0)$ there. Let $S=\{t\in[a_-,a]:(Z,R)=(z_0,R_0)\text{ on }[0,t]\}$. Then $S$ is closed and contains $a_-$. If $t\in S$ with $t<a$, then $R(t)=R_0(t)>0$, so both fluxes remain positive on a short interval $[t,t+\iota]\subset[a_-,a]$, and ordinary uniqueness extends equality there. Thus $S$ is open to the right below $a$; closedness gives $a\in S$.

At $x=a$, every $h=0$ solution has data $(c,0)$. On $[a,b]$, while $Z=c+D>0$, write $E=R$ and use $f=\lambda c^2/\varepsilon$:

$$
D'=\Theta(E),\qquad E'=-\lambda(2cD+D^2).
$$

For $|D|\le c/2$, define

$$
H(D,E)=\frac23|E|^{3/2}+\lambda\left(cD^2+\frac{D^3}{3}\right).
$$

The potential $W(D):=\lambda(cD^2+D^3/3)$ is nonnegative on $[-c/2,c/2]$ and vanishes only at $D=0$, because $c+D/3\ge5c/6$ there. The preceding ODE gives $H'=0$ while $|D|\le c/2$. Starting with $H(0,0)=0$, a first contact with $|D|=c/2$ would give $H\ge W(\pm c/2)>0$, impossible. Hence $|D|<c/2$ throughout $[a,b]$, and then $H\equiv0$ forces $D=E=0$. Thus every $h=0$ solution agrees with $z_0$ up to $b$ and has data $(c,0)$ at $b$.

Fix such a solution $(Z,R)$. Choose $\delta>0$ so small that

$$
\delta<c/2,\qquad 4\lambda(c+\delta)\delta<\frac m2.
\tag{R}
$$

Since $Z(b)=z_0(b)=c$, choose $\ell\in(0,b_+-b)$ such that $|Z-c|<\delta$ and $|z_0-c|<\delta$ on $[b,b+\ell]$. On this interval $Z,z_0>0$, and

$$
|Z^2-z_0^2|\le |Z-z_0|(Z+z_0)<(2\delta)\,2(c+\delta)=4(c+\delta)\delta.
$$

Using $R_0'\le-m$ on $[b,b_+]$, condition (R) gives

$$
R'=R_0'-\lambda(Z^2-z_0^2)\le -m+\lambda|Z^2-z_0^2|<-\frac m2,
$$

while also $R_0'\le-m$. The comparison fact with common zero initial flux at $b$ gives $(Z,R)=(z_0,R_0)$ on $[b,b+\ell]$. Put $s=b+\ell$. Then $R_0(s)\le-m\ell<0$. Let $S'=\{t\in[s,1]:(Z,R)=(z_0,R_0)\text{ on }[s,t]\}$. As before, ordinary uniqueness in the negative-flux region makes $S'$ open to the right below $1$, and continuity makes it closed; hence $1\in S'$. Therefore the $h=0$ solution is unique.

Consequently, if $h_n\downarrow0$ and $(Z_{h_n},R_{h_n})$ is any choice of solutions, compactness in $C^1\times C^0$ and passage to the integral equations give a subsequential limit solution with $h=0$, hence the limit is $(z_0,R_0)$. Since every subsequential limit is the same, and otherwise a contradiction sequence would exist, we obtain

$$
\sup_{0\le h\le h_0}\left(\|Z_h-z_0\|_\infty+\|R_h-R_0\|_\infty\right)\to0
\quad\text{as }h_0\downarrow0,
$$

uniformly over all chosen solutions for $0\le h\le h_0$.

By uniform continuity of $\Phi$ on $[-M_0-1,M_0+1]$, choose $\delta_1\in(0,1)$ such that

$$
\lambda|\Phi(r)-\Phi(s)|<\frac m2
\quad\text{whenever }|r|,|s|\le M_0+1,\ |r-s|<\delta_1.
\tag{C}
$$

Let $m_{\mathrm{int}}:=\min_{[a_-,b_+]}z_0>0$. Shrinking $h_0\in(0,1]$, we may assume for every chosen solution with $0\le h\le h_0$,

$$
\|Z_h-z_0\|_\infty<\min\{\delta_1,m_{\mathrm{int}}/2\},\qquad
\|R_h-R_0\|_\infty<\sigma/2.
$$

Then

$$
R_h\ge\sigma/2\ \text{on }[0,a_-],\quad
R_h\le-\sigma/2\ \text{on }[b_+,1],\quad
Z_h\ge m_{\mathrm{int}}/2\ \text{on }[a_-,b_+],
\tag{1}
$$

and, a.e. on $[a_-,a]\cup[b,b_+]$,

$$
R_h'=R_0'-\lambda(\Phi(Z_h)-\Phi(z_0))\le-m+\frac m2=-\frac m2,
\tag{2}
$$

by (C). These estimates hold before uniqueness for $h>0$.

For $0<h\le h_0$, two chosen solutions agree on $[0,a_-]$ by positive-flux uniqueness; at $a_-$ they have the same data and both satisfy (2) on $[a_-,a]$, so the comparison fact gives uniqueness on $[0,a]$. Define there

$$
U_h=\frac{Z_h-z_0}{h},\qquad V_h=\frac{R_h-R_0}{h}.
$$

Since $Z_h,z_0>0$ on $[0,a]$, the secant coefficients satisfy

$$
U_h'=A_hV_h,\qquad V_h'=-\lambda B_hU_h,
$$

with

$$
A_h\le C R_0^{-1/2}\le C(a-x)^{-1/2}\in L^1(0,a)\ \text{on }[0,a),\qquad B_h\le C,
$$

$V_h(0)=2\alpha_0+h\to2\alpha_0$,
$A_h\to\frac12R_0^{-1/2}$ in $L^1(0,a)$, and $B_h\to2z_0$ uniformly. Comparing this system with the defining system for $Y_-,K_-$, and applying Gronwall with the displayed integrable bound and with forcing terms tending to $0$ in $L^1$, yields

$$
U_h\to Y_-,\qquad V_h\to K_-\quad\text{uniformly on }[0,a].
\tag{3}
$$

After shrinking $h_0$, hypothesis 3, (3) and the identities $Z_h(a)-c=hU_h(a)$, $R_h(a)=hV_h(a)$ give

$$
Z_h(a)>c,\qquad R_h(a)\ne0,\qquad |Z_h(a)-c|+|R_h(a)|<c/4,
\tag{4}
$$

and $R_h(a)$ has the fixed sign $\varsigma:=\operatorname{sgn}K_-(a)$.

On the flat segment $[a,b]$, set $D=Z_h-c$, $E=R_h$. For $|D|\le c/2$ the same energy $H(D,E)=\frac23|E|^{3/2}+W(D)$, with $W(D)=\lambda(cD^2+D^3/3)$, is conserved. Choose $\eta_*<\min\{W(-c/2),W(c/2)\}$. Since $Z_h(a)-c\to0$ and $R_h(a)\to0$, shrink $h_0$ so that the entering energy

$$
\eta_h:=H(Z_h(a)-c,R_h(a))
$$

satisfies $0<\eta_h<\eta_*$ for $0<h\le h_0$. Conservation then keeps $|D|<c/2$ on $[a,b]$; otherwise a first contact with $|D|=c/2$ would force $H\ge\eta_*$.

For $0<\eta<\eta_*$, let $D_-(\eta)<0<D_+(\eta)$ solve $W(D)=\eta$. Define

$$
Q_\eta(D)=\left(\frac32(\eta-W(D))\right)^{1/3},\qquad
P(\eta)=2\int_{D_-(\eta)}^{D_+(\eta)}Q_\eta(D)^{-1}\,dD.
$$

Where $E>0$ or $E<0$, separation gives $D'=Q_\eta(D)$ or $D'=-Q_\eta(D)$. At $D_\pm(\eta)$, $E'=-W'(D_\pm(\eta))\ne0$, so the solution crosses the turning point immediately and the quadrature determines the crossing times uniquely; this also proves uniqueness on $[a,b]$ for $0<h\le h_0$. Since on $[-c/2,c/2]$ one has $W(D)\ge c_1D^2$ and $|W'(D)|\ge c_1|D|$, it follows that $|D_\pm(\eta)|\le C\eta^{1/2}$ and

$$
P(\eta)\le C(|D_-(\eta)|^{1/3}+D_+(\eta)^{1/3})\le C\eta^{1/6}\to0.
\tag{5}
$$

The substitutions $D=D_+(\eta)t$ and $D=-|D_-(\eta)|t$ show continuity of $P$ for $\eta>0$; together with (5) this extends $P$ continuously by $P(0)=0$.

Let $L:=b-a$, $d_h:=Z_h(a)-c>0$, $e_h:=R_h(a)$. If $\varsigma=+1$, the first turning times are

$$
\tau_+(h)=\int_{d_h}^{D_+(\eta_h)}Q_{\eta_h}(D)^{-1}\,dD,\qquad
\tau_-(h)=\tau_+(h)+\int_{D_-(\eta_h)}^{D_+(\eta_h)}Q_{\eta_h}(D)^{-1}\,dD.
$$

If $\varsigma=-1$, they are

$$
\tau_-(h)=\int_{D_-(\eta_h)}^{d_h}Q_{\eta_h}(D)^{-1}\,dD,\qquad
\tau_+(h)=\tau_-(h)+\int_{D_-(\eta_h)}^{D_+(\eta_h)}Q_{\eta_h}(D)^{-1}\,dD.
$$

The data $d_h,e_h$ are continuous for $h>0$ by uniqueness and compactness on $[0,a]$. Affine substitutions in the displayed partial integrals, dominated by $(1-t)^{-1/3}$, give continuity of $\tau_\pm$ on $(0,h_0]$. Since $0\le\tau_\pm(h)\le P(\eta_h)$, (5) extends them continuously by $\tau_\pm(0)=0$.

For $0<h\le h_0$, (2) and the comparison fact give uniqueness of the continuation on $[b,b_+]$, and $R_h\le-\sigma/2$ gives ordinary uniqueness on $[b_+,1]$. Together with the already established uniqueness on $[0,b]$, this proves global uniqueness for every $0<h\le h_0$. Compactness and uniqueness now imply continuity of $h\mapsto(Z_h,R_h)$ on $[0,h_0]$ in $C^1([0,1])\times C([0,1])$. Put $T(h):=Z_h(1)$.

Fix $0<H\le h_0$ and $n\ge1$, and define on $[0,H]$

$$
S_n^\pm(h):=\tau_\pm(h)+nP(\eta_h).
$$

Then $S_n^\pm(0)=0<L$. Since $\eta_H>0$, $P(\eta_H)>0$, so $S_n^\pm(H)>L$ for all sufficiently large $n$. Continuity gives $h_n^\pm\in(0,H)$ with $S_n^\pm(h_n^\pm)=L$. Thus

$$
R_{h_n^\pm}(b)=0,\qquad Z_{h_n^\pm}(b)-c=D_\pm(\eta_{h_n^\pm}).
\tag{6}
$$

Also $h_n^\pm\to0$: otherwise $P(\eta_h)$ would be bounded below by some $p_\delta>0$ on a subsequence interval $[\delta,H]$, contradicting $L\ge n p_\delta$ for large $n$.

Fix $\diamond\in\{+,-\}$, write $h_n=h_n^\diamond$ and $d_n=D_\diamond(\eta_{h_n})$. On $[b,1]$ define

$$
U_n=\frac{Z_{h_n}-z_0}{d_n},\qquad V_n=\frac{R_{h_n}-R_0}{d_n}.
$$

By (6), $U_n(b)=1$, $V_n(b)=0$, while $Y_+(b)=1$, $K_+(b)=0$. Since $h_n\to0$, $d_n\to0$. On $[b,b_+]$, both $R_{h_n}$ and $R_0$ start from $0$ at $b$ and satisfy the negative derivative bound (2), so the $\Theta$-secants are dominated by $C(x-b)^{-1/2}$; on $[b_+,1]$ they are bounded. Also the $\Phi$-secants are bounded and converge. Dominated convergence gives

$$
A_n\to\frac12|R_0|^{-1/2}\ \text{in }L^1(b,1),\qquad
B_n\to2z_0\ \text{in }L^1(b,1).
$$

Gronwall therefore yields $U_n\to Y_+$, $V_n\to K_+$ uniformly on $[b,1]$. Since $z_0(1)=0$,

$$
\frac{T(h_n^\diamond)}{d_n}=U_n(1)\to Y_+(1).
\tag{7}
$$

For large $n$, both ratios have the nonzero sign of $Y_+(1)$. Since $D_+>0$ and $D_-<0$, $T(h_n^+)$ and $T(h_n^-)$ have opposite signs; sorting these two slopes gives $0<u<v<H$ with $T(u)T(v)<0$.

The preceding sign-bracket statement holds for every $0<H\le h_0$. Hence for each $0<\rho<h_0$, continuity gives at least one root in $(0,H)$ for every $H<\rho$. If only finitely many roots lay in $(0,\rho)$, choose $s>0$ below the least of them, or any $s<\rho$ if there are none; applying the sign-bracket statement with $H=s$ gives another root in $(0,s)$, contradiction. Thus there are infinitely many terminal roots in every $(0,\rho)$.

Set $h_*:=h_0$. If $0<h\le h_*$ and $T(h)=0$, then (1) gives

$$
Z_h'\ge\sqrt{\sigma/2}>0\ \text{on }[0,a_-],\qquad
Z_h\ge m_{\mathrm{int}}/2>0\ \text{on }[a_-,b_+],\qquad
Z_h'\le-\sqrt{\sigma/2}<0\ \text{on }[b_+,1].
$$

Using $Z_h(0)=Z_h(1)=0$, integration from the endpoints yields $Z_h>0$ on $(0,a_-]\cup[b_+,1)$; the middle estimate covers $[a_-,b_+]$. Hence every positive terminal root is a positive transformed solution. Choose two distinct terminal roots $h_1,h_2>0$. They are distinct functions because $Z_{h_i}'(0)=\alpha_0+h_i$ are distinct, and both differ from $z_0$, whose initial slope is $\alpha_0$. Together with $z_0$, this gives at least three distinct positive transformed shooting solutions for the same $f,\lambda,\varepsilon$.
<!-- hyra:end-body -->
