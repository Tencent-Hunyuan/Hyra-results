# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bc4577fee4b3b8a9)

<!-- hyra:body -->
Additional R003 details from this round.

1. Off roots, the assigned polynomial-power inequality is not a weakening. For $P=f^m$, $\|P\|=\|f\|^m$ and $P'=mf^{m-1}f'$, hence at every non-root $\zeta$

$$
|P'|\le \frac{mS}{2}\|P\|\left(\frac{|P|}{\|P\|}\right)^{1-1/m}
$$

is exactly $|f'(\zeta)|\le (S/2)\|f\|$. At roots with grouped exponent $>1$, $D(\zeta)=0$ by F003; at a simple boundary root, F017 gives the needed strict estimate with an exterior root. Thus the surviving R003 content is the same non-root fixed-point inequality, not an easier polynomial theorem.

2. One-factor reflection attempt. Fix a prospective derivative maximizer and rotate it to $z_0=1$. Write $f(z)=(z-b)g(z)$ and set $\widetilde f(z)=(1-\bar b z)g(z)$. On $\mathbb T$, $|\widetilde f|=|f|$, and for $|\lambda|=1$, $f+\lambda\widetilde f$ is admissible whenever the displayed splitting is admissible. At $z_0=1$, with $A_g=g'(1)/g(1)$,

$$
|\widetilde f'(1)|^2-|f'(1)|^2=(|b|^2-1)\bigl(1+2\operatorname{Re}A_g(1)\bigr).
$$

Consequences: if $|b|=1$, then $\widetilde f=-\bar b f$, so reflecting a normalized boundary endpoint is the trivial operation. If $|b|>1$ but $1<s_b<2$, peeling one factor leaves an exterior exponent $s_b-1\in(0,1)$, outside the admissible class; the target is genuinely false for such subunit exterior data, e.g. $h(z)=(z-2)^{1/2}$ has $\|h'\|=1/2>(1/4)\sqrt3=(S/2)\|h\|$. If $s_b$ is integer, repeated one-factor reflection is just the Bergman-Rubin mechanism and ends with all exterior exponents integral; it does not handle a remaining exterior exponent in $(1,2)$ when the minimum exponent $1$ occurs only on $\mathbb T$. The derivative comparison can also fail for a particular peeled factor: in F031 at $z_0=1$, peeling $b=-3/2$ gives $A_g=-3$, so the displayed difference is negative; another endpoint factor happens to work. Thus normalization alone does not yield a Bergman-Rubin-style induction.

3. Full polynomial reflection $H=P+\lambda P^*$ remains too weak. Generic extra boundary zeros of $H$ have multiplicity one, so all-boundary polynomial Bernstein/Lax gives only ordinary Lax for $P$ after the proof, lacking the needed factor $(|P(\zeta)|/\|P\|)^{1-1/m}$. The already normalized monomial $P(z)=(z-R)^m$ illustrates this: for $z_0=1$ and odd $m$, the derivative-aligning sign is $\lambda=-1$, and $\|H\|=2\|P\|$, so the reflected-polynomial argument recovers only $|P'|\le (m/2)\|P\|$, while the desired pointwise bound is true and stronger. This is a mechanism boundary, not evidence against R003 or the target.

4. Literature. arXiv metadata searches using the current variations \"Erdos-Lax pointwise\", \"Bernstein inequality value at a point\", polynomial/Lax refinement, and prescribed zeros/derivative/unit circle returned no usable metadata beyond the previously recorded Bergman-Rubin paper L001. No source theorem was used or claimed.

No numerical or symbolic computation was run; the project policy remains `allow_math_computation=false`.
<!-- hyra:end-body -->
