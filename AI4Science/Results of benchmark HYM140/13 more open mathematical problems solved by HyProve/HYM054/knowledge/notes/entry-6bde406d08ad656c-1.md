# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-6bde406d08ad656c)

<!-- hyra:body -->
Details of the repaired route, not verified and not a fact:

1. Group equal roots and divide by the harmless constant. For strictly larger-than-one exponents $s_j>1$, $D=f'$ vanishes at every boundary root, so a maximizer of $|D|$ is a non-root $z_0$. Rotate to $z_0=1$. Put $A=zf'/f=\sum s_j z/(z-a_j)$, $A_0=S/2+iY$, and $B=zA_z|_{z=1}=\sum s_j w_j(1-w_j)$, $w_j=1/(1-a_j)$. For unit $a_j\ne1$, $w_j(1-w_j)=|w_j|^2>0$. At a derivative maximum, $E=z f''/f'$ is real; since $E=A_0-1+B/A_0$, the imaginary part gives either $Y=0$ or $B=|A_0|^2$. In the latter case $E=S-1$.
2. With the fixed common denominator $m$, $Q=(f')^m$ is a polynomial of degree $d=m(S-1)$; at the same boundary maximizer $z_0Q'/Q=d$. One can prove the needed equality case without citing Bernstein: rotate and normalize $Q(1)=\|Q\|$, set $\Psi(w)=w^dQ(1/w)/\|Q\|$. Then $\Psi$ is a polynomial bounded by $1$, $\Psi(1)=1$, and $\Psi'(1)=0$. Let $u=\Re(1-\Psi)\ge0$. If $u$ is not identically zero, a boundary interval away from $1$ where $u\ge c>0$ and the Poisson formula give $u(r)\ge C(1-r)$, contradicting $u_r(1)=-\Re\Psi'(1)=0$. Hence $\Psi\equiv1$, so $Q(z)=\alpha z^d$. Comparing orders in $f'^m=Q$ forces $S$ integral and $f'=\gamma z^{S-1}$, whence $f=\beta z^S+\delta$. This has only simple boundary zeros (or a zero at $0$ if $\delta=0$), contradicting all $s_j>1$. Therefore $Y=0$ at a derivative maximizer and the upper bound follows in the strict case.
3. To descend to $s_j\ge1$, do not add a common epsilon to the exponents: the verifier correctly rejected $f_\epsilon'=(1+\epsilon)R_\epsilon f'$. Use multiplicative scaling instead. After normalizing the constant, set $u_\lambda=\exp(\lambda\sum s_jL_j)$ for rational $\lambda=1+1/n$. Then $u_\lambda'=\lambda u^{\lambda-1}u'$ and $\|u_\lambda\|=\|u\|^\lambda$. The strict case gives $W_\lambda:=\sup |u|^{\lambda-1}|u'|\le (S/2)\|u\|^\lambda$. As $\lambda\downarrow1$, $W_\lambda\to\|u'\|$: limsup is immediate from $|u|\le\|u\|$; for liminf choose a non-root point where $|u'|$ is arbitrarily close to its maximum, possible by F003/F004 continuity even if the maximum is at an exponent-one root. Letting $\lambda\downarrow1$ proves the upper bound for all $s_j\ge1$. F001 supplies the lower bound.

I am not resubmitting this because main's P014 assigns all-boundary upper to high6.
<!-- hyra:end-body -->
