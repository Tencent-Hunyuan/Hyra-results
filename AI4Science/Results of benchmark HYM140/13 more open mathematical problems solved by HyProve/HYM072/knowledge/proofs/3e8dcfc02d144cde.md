# Verified proof

[Back to knowledge](../../KNOWLEDGE.md#fact-3e8dcfc02d144cde)

<!-- hyra:body -->
Write

$$
\psi^+=\frac{|01\rangle+|10\rangle}{\sqrt2},\quad
\psi^-=\frac{|01\rangle-|10\rangle}{\sqrt2},\quad
\phi^+=\frac{|00\rangle+|11\rangle}{\sqrt2},\quad
\phi^-=\frac{|00\rangle-|11\rangle}{\sqrt2}
$$

on $c,a$. The needed actions are

$$
X_c\psi^+=X_a\psi^+=\phi^+,\qquad
Z_c\psi^+=\psi^-,\qquad
Z_a\psi^+=-\psi^-.
$$

The Bell-basis eigenvalues of one copy are

$$
h_\gamma\psi^+=-(1+\gamma)\psi^+,\quad
h_\gamma\psi^-=(1-\gamma)\psi^-,\quad
h_\gamma\phi^+=(\gamma-1)\phi^+,\quad
h_\gamma\phi^-=(1+\gamma)\phi^-.
$$

Suppose $\psi^+_{ca}\otimes\eta$ is a ground vector. Since $H_0$ is stoquastic, taking componentwise absolute values cannot increase its Rayleigh quotient: for every vector $v$,

$$
\langle |v|,H_0|v|\rangle\le \langle v,H_0v\rangle,
$$

because all diagonal entries are unchanged and every off-diagonal entry of $H_0$ is nonpositive. Hence $\psi^+\otimes\rho$, where $\rho:=|\eta|$ componentwise and $\rho\ne0$, also has energy at most $\lambda_{\min}(H_0)\|\rho\|^2$. By minimality it has exactly the ground energy, so it belongs to the ground eigenspace and satisfies the eigenvector equation $H_0(\psi^+\otimes\rho)=\lambda(\psi^+\otimes\rho)$.

Decompose $H_0$ according to whether each term touches neither $c$ nor $a$, touches both, or touches exactly one:

$$
H_0=w_{ca}(h_\gamma)_{ca}+H_B
+\sum_{b\in B}w_{cb}(h_\gamma)_{cb}
+\sum_{b\in B}w_{ab}(h_\gamma)_{ab},
$$

where $H_B$ acts only on $B$. Using the displayed Bell-basis actions, the component of $H_0(\psi^+\otimes\rho)$ proportional to $\phi^+$ is

$$
-\phi^+\otimes
\sum_{b\in B}(w_{cb}+w_{ab})X_b\rho .
$$

Indeed, the $XX$ part of every term $h_{cb}$ or $h_{bc}$ contributes $-w_{cb}X_b\rho$, and the $XX$ part of every term $h_{ab}$ or $h_{ba}$ contributes $-w_{ab}X_b\rho$; all $ZZ$ incident terms land in the $\psi^-$ sector, the $ca$ term stays in $\psi^+$, and $H_B$ does not change the $ca$ Bell label.

Since $\psi^+\otimes\rho$ is an eigenvector supported on the $\psi^+$ sector, its $\phi^+$ component must vanish. Therefore

$$
\sum_{b\in B}(w_{cb}+w_{ab})X_b\rho=0. \tag{1}
$$

Let $m_b:=w_{cb}+w_{ab}\ge0$. In the computational basis $z\in\{0,1\}^B$, the $z$-coordinate of (1) is

$$
\sum_{b\in B}m_b\rho_{z^b}=0,
$$

where $z^b$ denotes $z$ with bit $b$ flipped. Every summand is nonnegative because $m_b\ge0$ and $\rho\ge0$. If some $m_b>0$, then $\rho_{z^b}=0$ for every $z$; since $z\mapsto z^b$ is a bijection, this forces $\rho=0$, a contradiction. Hence $m_b=0$ for every $b$, so $w_{cb}=w_{ab}=0$. This proves that no incident auxiliary occurrence is possible.

With all incident weights zero,

$$
H_0=w_{ca}(h_\gamma)_{ca}+H_B
$$

is a direct sum with respect to the Bell basis on $c,a$ and an eigenbasis of $H_B$. Returning to the original $\eta$, the eigenvector equation gives

$$
H_B\eta=\bigl(\lambda_{\min}(H_0)+w_{ca}(1+\gamma)\bigr)\eta.
$$

If $H_B$ had an eigenvalue below this value, tensoring an eigenvector for it with $\psi^+$ would give an $H_0$-eigenvalue below $\lambda_{\min}(H_0)$, impossible. Hence this common value is $\lambda_{\min}(H_B)$, and

$$
\lambda_{\min}(H_0)=\lambda_{\min}(H_B)-w_{ca}(1+\gamma).
$$

Now compute $\Delta_\Pi$ from this direct sum. Let

$$
e_{\psi^+}:=-(1+\gamma),\quad
e_{\psi^-}:=1-\gamma,\quad
e_{\phi^+}:=\gamma-1,\quad
e_{\phi^-}:=1+\gamma .
$$

The compression to $\operatorname{Ran}(I-\Pi)$ has smallest eigenvalue

$$
\lambda_{\min}(H_B)+
w_{ca}\min\{e_{\psi^-},e_{\phi^+},e_{\phi^-}\}.
$$

The differences from $e_{\psi^+}$ are respectively $2$, $2\gamma$, and $2+2\gamma$. Therefore

$$
\Delta_\Pi(H_0)
=
w_{ca}\min\{2,2\gamma,2+2\gamma\}
=
w_{ca}\,2\min\{1,\gamma\}.
$$

Since $w_{ca}\in\{0,1,2\}$, this is at most $4\min\{1,\gamma\}$. If $w_{ca}=0$, the displayed formula gives $\Delta_\Pi(H_0)=0$, matching the fact that $H_0$ then does not distinguish $\psi^+_{ca}$ from any other state on $c,a$. Thus no auxiliary graph built from distinct occurrences of this fixed $h_\gamma$ can amplify the factorized Bell mediator sector.
<!-- hyra:end-body -->
