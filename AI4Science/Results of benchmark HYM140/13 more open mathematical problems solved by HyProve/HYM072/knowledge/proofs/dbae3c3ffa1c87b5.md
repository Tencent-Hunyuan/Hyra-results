# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-dbae3c3ffa1c87b5)

<!-- hyra:body -->
We prove the existential claim by exhibiting the requested diagonal operator.

Write computational strings in the order $uvcab$, where $u,v,c,a,b\in\{0,1\}$. In the following displayed polynomial, a symbol $u$ means the projector $|1\rangle\langle1|_u$, and a product such as $ua$ means the product of the corresponding projectors. Define the diagonal operator $D$ by its eigenvalue

$$
\begin{aligned}
E(u,v,c,a,b)={}&1+\frac{41}{4}u-\frac{23}{4}v-c+\frac{2}{3}a+\frac{31}{2}b
-\frac{23}{6}uv-8uc-\frac{50}{3}ua+8ub\\
&+\frac{22}{3}vc+\frac{46}{3}va-\frac{22}{3}vb+16ca-\frac{27}{2}cb-16ab .
\end{aligned}
$$

This is a finite sum of diagonal terms supported on at most two qubits.

The conjecture's isometry has

$$
P=\operatorname{span}\{00000,01000,10010,11010,00100,01101,10111,11100\}.
$$

A direct substitution gives the following complete table of diagonal entries, with columns indexed by $uv$:

$$
\begin{array}{cc c|cccc}
c&b&a&00&01&10&11\\ \hline
0&0&0&1&-\frac{19}{4}&\frac{45}{4}&\frac53\\
0&0&1&\frac53&\frac{45}{4}&-\frac{19}{4}&1\\
0&1&0&\frac{33}{2}&\frac{41}{12}&\frac{139}{4}&\frac{107}{6}\\
0&1&1&\frac76&\frac{41}{12}&\frac{11}{4}&\frac76\\
1&0&0&0&\frac{19}{12}&\frac94&0\\
1&0&1&\frac{50}{3}&\frac{403}{12}&\frac94&\frac{46}{3}\\
1&1&0&2&-\frac{15}{4}&\frac{49}{4}&\frac83\\
1&1&1&\frac83&\frac{49}{4}&-\frac{15}{4}&2
\end{array}
$$

The entries on $P$ are therefore

$$
1,\ -\frac{19}{4},\ -\frac{19}{4},\ 1,\ 0,\ -\frac{15}{4},\ -\frac{15}{4},\ 0,
$$

respectively, so $\max_{x\in P}E_x=1$. Every entry in the table outside the eight displayed $P$-strings is strictly larger than $1$. Hence

$$
E_z-E_x>0\qquad(z\in Q,\ x\in P),
$$

as required.

We next compute $H_{\le2}(2)=PDP+2PVP+4K$. Since $V=-X_uX_v$ is the involution flipping both $u$ and $v$, for distinct $x,y\in P$ there is no $z$ with $V_{yz}V_{zx}\ne0$: $z$ would have to equal both $x$ flipped in $u,v$ and $y$ flipped in $u,v$, forcing $x=y$. Thus $K_{yx}=0$ for every off-diagonal pair $x\ne y$ in $P$.

The only active pair connected by $V$ inside $P$ is

$$
00100=|00;1;00\rangle \longleftrightarrow 11100=|11;1;00\rangle .
$$

Indeed, the displayed definition of $\beta$ gives equality of the ancilla values for that pair alone; the complementary pairs in selector $0$, and the pair $01\leftrightarrow10$ in selector $1$, have unequal ancilla values and hence are mapped by $V$ outside $P$. Therefore $2PVP$ contributes exactly $-2F$ in the $c=1$ block, and no other off-diagonal contribution, while off-diagonal $K$ vanishes. Since

$$
h_S=2Z_uZ_v-2F,
$$

this matches the target off-diagonal matrix entries for $\eta=1$.

For a diagonal entry $x\in P$, the only possible $Q$-intermediate is $x$ flipped in $u,v$. If that flipped string lies in $Q$, then

$$
4K_{xx}=-\frac{4}{E_{Vx}-E_x};
$$

if it lies in $P$, then $K_{xx}=0$. From the table:

$$
\begin{array}{c|c|c|c}
x & E_x & E_{Vx} & E_x+4K_{xx}\\ \hline
00000 & 1 & \frac53 & -5\\
01000 & -\frac{19}{4} & \frac{45}{4} & -5\\
10010 & -\frac{19}{4} & \frac{45}{4} & -5\\
11010 & 1 & \frac53 & -5\\
00100 & 0 & 11100\in P & 0\\
01101 & -\frac{15}{4} & \frac{49}{4} & -4\\
10111 & -\frac{15}{4} & \frac{49}{4} & -4\\
11100 & 0 & 00100\in P & 0
\end{array}
$$

For $00000$ and $11010$, the denominator is $2/3$, so $4K=-6$. For $01000,10010,01101,10111$, the denominator is $16$, so $4K=-1/4$. Thus the diagonal part of $H_{\le2}(2)$ is $-5$ throughout the $c=0$ block, is $0$ on $00,11$ in the $c=1$ block, and is $-4$ on $01,10$ in the $c=1$ block.

Choose

$$
\gamma_0=-5,\qquad \gamma_1=-2.
$$

Then

$$
\gamma_0 I_{uv}\otimes\Pi_0^{(c)}
+
\bigl(h_S+\gamma_1I_{uv}\bigr)\otimes\Pi_1^{(c)}
$$

has diagonal entries $-5$ for $c=0$, $0$ for $c=1,uv\in\{00,11\}$, and $-4$ for $c=1,uv\in\{01,10\}$; its only off-diagonal entry is $-2$ between $00$ and $11$ in the $c=1$ block. These are exactly the entries computed for $H_{\le2}(2)$ on $P$. Hence the displayed $D$, together with $\lambda=2$, realizes the selector through second order with $\gamma_0=-5$, $\gamma_1=-2$, and $\eta=1$, proving the conjecture.
<!-- hyra:end-body -->
