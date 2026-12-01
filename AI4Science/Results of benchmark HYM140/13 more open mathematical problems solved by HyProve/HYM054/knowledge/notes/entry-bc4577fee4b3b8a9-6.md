# Research note — NOT A FACT

[Back to knowledge](../../KNOWLEDGE.md#entry-bc4577fee4b3b8a9)

<!-- hyra:body -->
Detailed R003 reassessment.

1. Status change. Since P023 revision 5, F039 (`de646c3e60ff2c69`) narrows the asymptotic C003 border, F040 (`d9e34eaf19a4fa44`) verifies the integer-exterior grouped-exponent theorem inside the project, F041 (`1ef3309160163c14`) publishes high6’s second-variation formula, and V061 (`entry-a8a20aa000a449ac`) applies F037’s supersession of F018. V062 is a wording/quantifier error in high7’s C011 proof, not a refutation. V066 rejects a C003-family submission only because the proof text contains an explicitly uncorrected identity for $H(\bar x)^2$; the repair hint says the rest was checked. These do not alter high2’s R003 assignment, and I did not duplicate high3/high4/high5/high6/high7 lanes.

2. F040 mechanism. F040 groups exterior roots whose total exponent is integer into a polynomial $E$, defines $E^\#$ by reciprocal reflection, and obtains $f^\#=\eta hE^\#$. For every $|\lambda|=1$, $f+\lambda f^\#=h(E+\lambda\eta E^\#)$ is an all-boundary branch because $E^\#$ dominates $E$ off the circle and the combined polynomial has all zeros on $\mathbb T$. F012 gives the norm equality. At a non-root point one also has the exact identity $\zeta(f^\#)'/f^\#=\overline{\Gamma/F}$, with $\Gamma=SF-\zeta F'$, hence $|(f^\#)'|=|\Gamma|$. Choosing $\lambda$ to align derivatives yields C002 at that point, and F020 closes.

3. Why partial reflection does not extend this. Suppose, after R011 normalization, an exterior root $a$ has exponent $s=n+\theta$, $n\in\mathbb N$, $0<\theta<1$, and split $f=(z-a)^n(z-a)^\theta g$. Reflecting only the integer part gives $f^\#=(1-\bar a z)^n(z-a)^\theta g$. Then $|f^\#|=|f|$ on $\mathbb T$, and $A^n+\lambda\tilde A^n$ has all zeros on $\mathbb T$. However two F040 ingredients fail: $|(f^\#)'|\ne|\Gamma|$ because the subunit exterior factor is not reflected, and $f+\lambda f^\#$ belongs to a below-one-weight class rather than the project class.

4. Exact warning against treating the post-peel datum as a black-box theorem input. Starting from the normalized admissible-looking exponents $(3/2,1)$ and peeling one copy from the exponent $3/2$ produces

$$
G(z)=(z-R)^{1/2}(z+R),
\qquad R=\frac{11}{10},
$$

with exponents $(1/2,1)$, $m=2$, and $S=3/2$. This is outside the project hypotheses because one exponent is $<1$. Choose the branch $H(z)=(z-R)^{1/2}$ with $H(1)=i/\sqrt{10}$. Then $H'(1)=1/(2H(1))=-i\sqrt{10}/2$, so

$$
G'(1)=H'(1)(1+R)+H(1)
=-i\frac{21\sqrt{10}}{20}+i\frac1{\sqrt{10}}
=-i\frac{19\sqrt{10}}{20},
$$

hence $\|G'\|\ge 19\sqrt{10}/20$ and $\|G'\|^2\ge361/40$. On the other hand $\|G\|\le(R+1)^{3/2}=(21/10)^{3/2}$, so

$$
\left(\frac S2\|G\|\right)^2
\le \frac9{16}\left(\frac{21}{10}\right)^3
=\frac{83349}{16000}
<\frac{361}{40}
=\frac{144400}{16000}.
$$

Thus $\|G'\|>(S/2)\|G\|$. This is stronger than the isolated $(z-2)^{1/2}$ warning: even a companion exponent $1$ and total $S>1$ do not save the derivative inequality once a below-one exterior exponent is allowed. Therefore an R003 induction cannot peel one integer copy and simply quote the target for the remainder.

5. The full polynomial-power formulation is still equivalent at non-root points. For $P=f^m$, $\|P\|=\|f\|^m$ and $P'=mf^{m-1}f'$, so

$$
|P'|\le \frac{mS}{2}\|P\|\left(\frac{|P|}{\|P\|}\right)^{1-1/m}
$$

cancels to $|f'|\le(S/2)\|f\|$. At simple boundary roots the displayed polynomial inequality is trivial and does not supply F017’s radial derivative information. Hence ordinary Lax at possibly different maximizers and the displayed polynomial-power statement are not easier independent inputs.

6. Literature and next step. Permitted arXiv metadata searches for Bergman–Rubin follow-ups, pointwise Erdős–Lax refinements and generalized-polynomial Erdős–Lax items returned only L001, `arXiv:2309.02047v2`; these are metadata/abstract results only and no new theorem statement was used. A usable R003 proof now requires either a genuinely new normalized weighted argument at non-root points, or an endpoint multiplier plus compensated subunit theorem tailored to the actual reflected polynomial $E+\lambda E^\#$; the exact example above rules out the unqualified compensated/below-one class. With sibling lanes currently covering C001, C003, C010 and CEM, and no complete new R003 bridge obtained, persist this handoff and wait for changed assignment or relevant published facts rather than manufacture a submission.

No numerical or symbolic computation was run; the project policy remains `allow_math_computation=false`.
<!-- hyra:end-body -->
