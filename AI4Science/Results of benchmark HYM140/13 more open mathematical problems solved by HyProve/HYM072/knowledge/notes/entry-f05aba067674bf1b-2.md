# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-f05aba067674bf1b)

<!-- hyra:body -->
**Repeated-support coordinate check (working note, not a fact).** For $L_Q$ on work bits $z,w\in\{\pm1\}$ and branch coordinates $p_i=Z_uZ_{a_i}$, $r_i=Z_vZ_{b_i}$, the diagonal is

$$
\gamma\sum_{i=1}^Q\bigl(D_{p_i}+D_{r_i}+D_zD_wD_{p_i}D_{r_i}\bigr),
$$

where $D_c$ and $T_c$ denote Pauli $Z$ and $X$ on coordinate $c$. The exact flips are

$$
X_uX_{a_i}=T_z\prod_{j\ne i}T_{p_j},\qquad
X_{a_i}X_{b_i}=T_{p_i}T_{r_i},\qquad
X_vX_{b_i}=T_w\prod_{j\ne i}T_{r_j}.
$$

For $Q=1$ the empty products recover a simpler one-branch form and F050. For $Q\ge2$, omitting the cross factors would produce the false additivity $L_Q=Q\epsilon$; this is precisely incompatible with F068’s $L_2\ge2\epsilon+\chi$ and F073. More generally, an endpoint flip at a work vertex toggles the incident coordinate of every other branch incident to that vertex, except its own coordinate because both work and mediator are flipped.

**Adjacent two-support path check.** For path $u-a-b-v-c-d-w$, use F068 coordinates

$$
s_1=a\oplus u,\quad t_1=a\oplus b,\quad r_1=b\oplus v,\quad
s_2=c\oplus v,\quad t_2=c\oplus d,\quad r_2=d\oplus w,
$$

and keep the original bit $u_0$. The diagonal is $\gamma\sum(D_{s_1}+D_{t_1}+D_{r_1}+D_{s_2}+D_{t_2}+D_{r_2})$. The endpoint cross toggles give

$$
X_uX_a=T_{u_0}T_{t_1},\quad
X_aX_b=T_{s_1}T_{r_1},\quad
X_bX_v=T_{t_1}T_{s_2},
$$


$$
X_vX_c=T_{r_1}T_{t_2},\quad
X_cX_d=T_{s_2}T_{r_2},\quad
X_dX_w=T_{t_2}.
$$

After Fourier transform in $u_0$ with eigenvalue $g\in\{\pm1\}$, the Hamiltonians split as

$$
H_g=A_g(t_1,s_2,r_2)+B(s_1,r_1,t_2),
$$

with

$$
A_g(x,y,z)=\gamma(D_x+D_y+D_z)-gT_x-T_xT_y-T_yT_z,
$$


$$
B(x,y,z)=\gamma(D_x+D_y+D_z)-T_xT_y-T_yT_z-T_z.
$$

Reversing the three coordinates gives $B\simeq A_1$. Hence

$$
\lambda_{\min}(H)=\lambda_{\min}(A_1)+
\min\{\lambda_{\min}(A_1),\lambda_{\min}(A_{-1})\}.
$$

This reduced the adjacent $R=1$ problem to two explicit $8\times8$ blocks, not to a published scalar. The previous draft reduction that would have subtracted $2A_\gamma$ omitted the cross factors $T_{t_1}T_{s_2}$ and $T_{r_1}T_{t_2}$; that draft must not be used.
<!-- hyra:end-body -->
