# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-6cb03edf1afd41b2)

<!-- hyra:body -->
All tensor factors below are ordered as work, external register $\mathcal R$, then fresh qubits, and every operator is lifted by identities on unnamed factors.

Put

$$
E:=-(s+f)>0,\qquad q_+:=\frac{r+\frac34-(s+f)}2=\frac{r-s-f+\frac34}{2}>0,\qquad q_-:=f<0,
$$

and

$$
\theta_+:=\frac{r+\frac34+s+f}{2},\qquad G_+:=q_+Z,\qquad G_-:=q_-Z.
$$

Since $r-s-f>5/4$, the number $R:=r+E$ satisfies $R>5/4$. For the one-edge matrix,

$$
h+EI=
\bigl((r+E)I+A\bigr)\otimes |0\rangle\langle0|_{\rm second}
+
\begin{pmatrix}0&0\\0&-2f\end{pmatrix}_{\rm first}\otimes |1\rangle\langle1|_{\rm second}.
$$

The first block has smallest eigenvalue $R-5/4>0$, and the second block has eigenvalues $0$ and $-2f>0$. Hence, with

$$
\gamma:=\min\left\{R-\frac54,\ -2f\right\}>0,
$$

we have

$$
h+EI\succeq \gamma\bigl(I-|01\rangle\langle01|\bigr),\qquad
\ker(h+EI)=\mathbb C|01\rangle,\qquad h\succeq-EI. \tag{1}
$$

Write $m_A:=|\mathcal L_A|$, $m_+:=|\mathcal L_+|$, $m_-:=|\mathcal L_-|$, and $m_{\rm act}:=m_A+m_++m_-$. Let

$$
\Delta:=r m_A+\theta_+m_+ +s m_-,
$$


$$
B_{\rm nom}:=\frac54 m_A+q_+m_+ +(-f)m_-,
\qquad
\Xi:=E m_{\rm act}+|\Delta|+B_{\rm nom}.
$$

The hypothesis on $S$ is $\gamma S\ge \Xi+m_+/\varepsilon+1$; set

$$
\Gamma:=\gamma S-\Xi .
$$

Then $\Gamma\ge m_+/\varepsilon+1>0$. If $m_+=0$, interpret $m_+/\varepsilon$ as $0$, so $\Gamma\ge1$.

The displayed construction has $N_{\rm pin}=S^2+S(m_A+m_+)+Sm_-=S^2+Sm_{\rm act}$ pin edges. Call those pin edges $E_{\rm pin}$, and call the active edges $E_{\rm act}$. Put

$$
C_0:=-E N_{\rm pin},
\qquad
C:=C_0+\Delta=-E N_{\rm pin}+\Delta,
$$


$$
K_{\rm nom}:=\sum_{u\in\mathcal L_A}A_u+\sum_{v\in\mathcal L_+}(G_+)_v+\sum_{w\in\mathcal L_-}(G_-)_w,
$$

and

$$
T:=\sum_{e\in E_{\rm act}}h_e.
$$

With this convention the actual Hamiltonian is

$$
H_{\rm mix}+Y=C_0I+\Phi+T+Y,\qquad
\Phi:=\sum_{e\in E_{\rm pin}}(h+EI)_e. \tag{2}
$$

All pin edges have desired local configuration $|01\rangle$: the complete core edges $(P_i,Q_j)$ want $P_i=0,Q_j=1$; the edges $(a_\alpha,Q_j)$ and $(b_\beta,Q_j)$ want the first mediator $0$; and the edges $(P_i,c_\gamma)$ want $c_\gamma=1$. Let $\mathcal K$ be the subspace on which

$$
P_i=0,\quad Q_j=1,\quad a_\alpha=0,\quad b_\beta=0,\quad c_\gamma=1
$$

for all indices, with work and external registers arbitrary. By (1), $\Phi\succeq0$ and $\Phi|_{\mathcal K}=0$. If a computational string is outside $\mathcal K$, then at least $S$ pin edges violate $|01\rangle$: if some $Q_j=0$, all $(P_i,Q_j)$ violate; if all $Q_j=1$ but some $P_i=1$, all $(P_i,Q_j)$ violate; if all $P_i=0,Q_j=1$ but some $a_\alpha$ or $b_\beta$ is $1$, all its anchor edges to the $Q$'s violate; and if all previous conditions hold but some $c_\gamma=0$, all $(P_i,c_\gamma)$ violate. Therefore, by (1),

$$
\Phi\succeq \gamma S\Pi_{\mathcal K^\perp}. \tag{3}
$$

Since $\Phi\ge0$ and has kernel $\mathcal K$, it is block diagonal across $\mathcal K\oplus\mathcal K^\perp$.

The external operator $Y$ preserves this decomposition. The A-active edges $(u,a_\alpha)$ preserve each $a_\alpha$; the negative-field active edges $(w,c_\gamma)$ preserve each $c_\gamma$. Hence $Y$, $T_A$, and $T_-$ preserve $\mathcal K$ and $\mathcal K^\perp$. The positive-field active edges $(b_\beta,v)$ may change $b_\beta$, so they are the only terms with off-diagonal blocks between $\mathcal K$ and $\mathcal K^\perp$.

On $\mathcal K$, every pin shift vanishes. An A edge $(u,a_\alpha)$ with $a_\alpha=0$ contributes $rI+A_u$. A positive edge $(b_\beta,v)$ with $b_\beta=0$ contributes

$$
\operatorname{diag}\left(r+\frac34,\ s+f\right)
=\theta_+I+q_+Z_v
=\theta_+I+(G_+)_v.
$$

A negative edge $(w,c_\gamma)$ with $c_\gamma=1$ contributes $sI+fZ_w=sI+(G_-)_w$. Therefore

$$
T|_{\mathcal K}=\Delta I+K_{\rm nom},
$$

and by (2) the $\mathcal K$-block of the actual Hamiltonian is

$$
A_{\mathcal K}=C_0I+\Delta I+K_{\rm nom}+Y
= C I+K_{\rm nom}+Y,
\qquad
a:=\lambda_{\min}(A_{\mathcal K})=C+\lambda_{\min}(K_{\rm nom}+Y). \tag{4}
$$

On $\mathcal K^\perp$, $T\ge -E m_{\rm act}I$ by $h\succeq-EI$ from (1), and $Y\ge\lambda_YI$ with $\lambda_Y:=\lambda_{\min}(Y)$. Hence, using (2) and (3),

$$
D_{\mathcal K^\perp}\succeq
\left(C_0+\gamma S-E m_{\rm act}+\lambda_Y\right)I. \tag{5}
$$

Also $K_{\rm nom}$ is a sum of $m_A$ copies of $A$, $m_+$ copies of $q_+Z$, and $m_-$ copies of $fZ$, so

$$
\|K_{\rm nom}\|\le B_{\rm nom}.
$$

Evaluating $K_{\rm nom}+Y$ on a unit ground vector of $Y$ gives

$$
\lambda_{\min}(K_{\rm nom}+Y)\le \lambda_Y+B_{\rm nom}. \tag{6}
$$

Subtracting $a=C+\lambda_{\min}(K_{\rm nom}+Y)=C_0+\Delta+\lambda_{\min}(K_{\rm nom}+Y)$ from (5) and using (6) gives

$$
D_{\mathcal K^\perp}-aI
\succeq
\left(\gamma S-E m_{\rm act}-\Delta-B_{\rm nom}\right)I
\succeq
\left(\gamma S-\Xi\right)I
=
\Gamma I. \tag{7}
$$

It remains to bound the off-diagonal block. Write $P:=\Pi_{\mathcal K}$ and $P^\perp:=I-P$. For a positive edge $(b_\beta,v_\beta)$, with $b_\beta$ as the first factor and $v_\beta$ as the second, the only matrix entry connecting $b_\beta=0$ to $b_\beta=1$ is

$$
-\lvert b_\beta=1,v_\beta=0\rangle\langle b_\beta=0,v_\beta=0\rvert
-\lvert b_\beta=0,v_\beta=0\rangle\langle b_\beta=1,v_\beta=0\rvert,
$$

because $t=0$. Let $V_\beta:\mathcal K\to\mathcal K^\perp$ flip $b_\beta$ from $0$ to $1$, leave all other fresh bits fixed, and act on work by $\lvert0\rangle\langle0\rvert_{v_\beta}$. Then

$$
P^\perp T P=-\sum_{\beta=1}^{m_+}V_\beta.
$$

Only positive-field edges contribute here: A and negative-field active edges change their first factor but keep their pinned second-factor mediator fixed, and external $Y$ is mediator-blind. If the block of $H_{\rm mix}+Y$ is written with $B=P H P^\perp$, then $B^\dagger=-\sum_\beta V_\beta$. For $\beta\ne\delta$, $V_\beta^\dagger V_\delta=0$, because $V_\delta$ creates a string with $b_\delta=1$ and $b_\beta=0$, while $V_\beta^\dagger$ acts only on strings with $b_\beta=1$. Also $V_\beta^\dagger V_\beta=\lvert0\rangle\langle0\rvert_{v_\beta}$ on $\mathcal K$. Hence

$$
B B^\dagger=\sum_{\beta=1}^{m_+}\lvert0\rangle\langle0\rvert_{v_\beta},
\qquad
\|B\|^2\le m_+. \tag{8}
$$

By (4) and (7), in the decomposition $\mathcal K\oplus\mathcal K^\perp$,

$$
H_{\rm mix}+Y-aI
\succeq
\begin{pmatrix}0&B\\ B^\dagger&\Gamma I\end{pmatrix}. \tag{9}
$$

If $m_+=0$, then $B=0$, so (9) is positive semidefinite and the global minimum is exactly $a$. If $m_+>0$, put $\eta_0:=m_+/\Gamma$. Since $\Gamma\ge m_+/\varepsilon+1$, one has $\eta_0<\varepsilon$. By (8) and a Schur complement,

$$
\begin{pmatrix}\eta_0I&B\\B^\dagger&(\Gamma+\eta_0)I\end{pmatrix}\succeq0,
$$

because

$$
B(\Gamma+\eta_0)^{-1}B^\dagger
\preceq \frac{m_+}{\Gamma+\eta_0}I
\preceq \frac{m_+}{\Gamma}I
=\eta_0I.
$$

Thus the right side of (9) is at least $-\eta_0I$, so

$$
\lambda_{\min}(H_{\rm mix}+Y)\ge a-\eta_0>a-\varepsilon.
$$

In both cases $\lambda_{\min}(H_{\rm mix}+Y)\ge a-\varepsilon$. The reverse inequality $\lambda_{\min}(H_{\rm mix}+Y)\le a$ follows by restricting to the subspace $\mathcal K$, where the compression is $A_{\mathcal K}$. Therefore, since $a=C+\lambda_{\min}(K_{\rm nom}+Y)$,

$$
C+\lambda_{\min}\!\left(K_{\rm nom}+Y\right)-\varepsilon
\le
\lambda_{\min}\!\left(H_{\rm mix}+Y\right)
\le
C+\lambda_{\min}\!\left(K_{\rm nom}+Y\right).
$$

Finally, all listed ordered pairs are distinct: the fresh $P,Q,a,b,c$ labels are pairwise disjoint from work and from each other as families; repetitions in a list use distinct mediators; and the core, anchor, and active edge families have different endpoint patterns. The case $m_{\rm act}=0$ is included; then $T=0$, $B=0$, and the same argument gives equality $C_0+\lambda_{\min}(Y)$ with $C=C_0$. The constants $E,\gamma,q_+,\theta_+,B_{\rm nom},\Xi$ depend only on the fixed interaction and the list sizes, so for algorithmic use $S=\left\lceil(\Xi+m_+/\varepsilon+1)/\gamma\right\rceil$ is a valid rational-computable choice.
<!-- hyra:end-body -->
