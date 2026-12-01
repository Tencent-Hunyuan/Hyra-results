# HYM012 · Coincidence of two morphisms to a double EPW sextic

*HY4*

## Problem

Let $X$ be a very general complex Gushel–Mukai fourfold, and let $j:Y\hookrightarrow X$ be a general hyperplane section. Write $\widetilde Y_{A(X)}$ for the associated double EPW sextic and $\widetilde Y^{\ge2}_{A(Y)}$ for the associated double EPW surface.

Use the stability conditions and numerical classes fixed in Appendix A.4 of the source. The moduli spaces of Bridgeland-stable objects in the Kuznetsov components have identifications

$$
M^X_{\sigma_X}(0,1)\cong\widetilde Y_{A(X)},\qquad
M^Y_{\sigma_Y}(0,1)\cong\widetilde Y^{\ge2}_{A(Y)}.
$$

Let

$$
f_{\mathrm{cat}}:\widetilde Y^{\ge2}_{A(Y)}\longrightarrow\widetilde Y_{A(X)}
$$

be the finite unramified morphism with Lagrangian image constructed in Appendix A.4 using these moduli-space identifications. Let $f_{\mathrm{IM}}$ be the geometric morphism for the same hyperplane-section pair constructed by Iliev and Manivel in the work cited below, which is reference [29] in the primary source.

Under the identifications used in Appendix A.4, do these two morphisms coincide?

$$
f_{\mathrm{cat}}=f_{\mathrm{IM}}.
$$

The source specifying the stability conditions, numerical classes, constructions, and identifications is Feyzbakhsh, Guo, Liu, and Zhang, *Double EPW cubes from twisted cubics on Gushel–Mukai fourfolds*, arXiv:2501.12964v1, Appendix A.4: https://arxiv.org/html/2501.12964v1#A1.SS4. Its reference [29] is Iliev and Manivel, *Fano manifolds of degree ten and EPW sextics*, Annales scientifiques de l’École Normale Supérieure 44 (2011), 393–426; this is the work defining the geometric morphism above.

## Solution

### Answer

**With the specified identifications, the displayed equality is undefined.** More precisely, with the conventions used in Appendix A.4 of Feyzbakhsh–Guo–Liu–Zhang (hereafter FGLZ), the morphism actually constructed by Iliev and Manivel has source and target

$$
\widetilde Y^{\perp,\ge 2}_{A(Y)}\longrightarrow \widetilde Y^\perp_{A(X)}
\qquad
\bigl(\text{equivalently } \widetilde Y^{\ge2}_{A(Y)^\perp}\to\widetilde Y_{A(X)^\perp}\bigr),
$$

not

$$
\widetilde Y^{\ge 2}_{A(Y)}\longrightarrow \widetilde Y_{A(X)}.
$$

FGLZ themselves identify the Iliev–Manivel map with the **dual** $(1,0)$ categorical morphism in Appendix A.3, Corollary A.9. Appendix A.4 concerns the non-dual $(0,1)$ morphism, and its final sentence is explicitly conditional: “We expect that this morphism coincides with the one in [29]”; they add that such an alignment would follow from a still-missing sheaf-theoretic description of $M^X_{\sigma_X}(0,1)$. Thus the problem's definition of $f_{\mathrm{IM}}$ as a map between the two spaces displayed in A.4 is not the construction in Iliev–Manivel. The equation $f_{\mathrm{cat}}=f_{\mathrm{IM}}$ is therefore ill-typed under the cited definitions.

If the intention was to transport Iliev–Manivel's dual morphism to the non-dual side by period/line transforms, Appendix A.4 does not specify such a transport for the given pair. Consequently the proposed equality is not determined by the data specified in the question. The unequivocally correct comparison is the dual one recalled below.

---

### 1. The categorical morphism in Appendix A.4

Let $X$ be a very general complex GM fourfold and $j:Y\hookrightarrow X$ a general hyperplane section. FGLZ Appendix A.4 uses the following theorem from the companion paper:

> **FGLZ, *Lagrangian families of Bridgeland moduli spaces from Gushel–Mukai fourfolds*, arXiv:2404.11598, Theorem 5.3 (published in Compositio Math. 161 (2025), 2091–2135).**  
> For a general GM fourfold $X$, a smooth hyperplane section $j:Y\hookrightarrow X$, a Serre-invariant stability condition $\sigma_Y$ on $\mathcal Ku(Y)$, and $\sigma_X\in\operatorname{Stab}^\circ(\mathcal Ku(X))$, the functor
>
> $$
> \operatorname{pr}_X\circ j_*
> $$
>
> induces a finite morphism
>
> $$
> q_j:M^Y_{\sigma_Y}(a,b)\longrightarrow M^X_{\sigma_X}(a,b).
> $$
>
> If $\gcd(a,b)=1$ and $\sigma_X$ is generic with respect to $a\Lambda_1+b\Lambda_2$, then $q_j$ has Lagrangian image, and if $Y$ is general, it is unramified.

The hypotheses required by this theorem are satisfied here: “very general” is stronger than “general”; a general hyperplane section is smooth; Appendix A.4 expressly uses a Serre-invariant $\sigma_Y$, $\sigma_X\in\operatorname{Stab}^{\circ}(\mathcal Ku(X))$, and a generic stability condition. For $(a,b)=(0,1)$, $\gcd(0,1)=1$.

Thus the categorical A.4 map is, before transporting through the asserted isomorphisms,

$$
q_j^{0,1}:M^Y_{\sigma_Y}(0,1)\longrightarrow M^X_{\sigma_X}(0,1),\qquad
[E]\longmapsto[\operatorname{pr}_X(j_*E)].
\tag{1}
$$

Appendix A.4 invokes the identifications

$$
M^X_{\sigma_X}(0,1)\cong\widetilde Y_{A(X)},\qquad
M^Y_{\sigma_Y}(0,1)\cong\widetilde Y^{\ge2}_{A(Y)}
\tag{2}
$$

and writes the transported map as $f_{\mathrm{cat}}$.

Two hypothesis checks for (2):

* The fourfold identification is Guo–Liu–Zhang, *Conics on Gushel–Mukai fourfolds, EPW sextics and Bridgeland moduli spaces*, arXiv:2203.05442, Theorem 1.1(2). It assumes $X$ very general and $\sigma_X$ generic; FGLZ’s Remark/Proposition 2.7 and A.4 place us in precisely that situation.
* The threefold identification is FGLZ Theorem A.8, citing Jacovskis–Lin–Liu–Zhang, *Categorical Torelli theorems for Gushel–Mukai threefolds*, arXiv:2108.02946, Theorems 7.12, 8.9 and Corollary 9.5. It applies to a general GM threefold and a Serre-invariant stability condition, both assumed here. Smoothness of the resulting surface is also recorded in A.4 from Perry–Pertusi–Zhao.

These give existence of $f_{\mathrm{cat}}$ with the advertised finite unramified and Lagrangian properties. They do **not** compare it with Iliev–Manivel.

---

### 2. What Iliev and Manivel actually construct

Let now $Z$ and $W$ denote Iliev–Manivel’s fourfold and threefold. Their paper is:

> A. Iliev and L. Manivel, *Fano manifolds of degree ten and EPW sextics*, Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 393–426; arXiv:0907.2781; DOI `10.24033/asens.2146`.

They work with

$$
Z=G(2,V_5)\cap H\cap Q,\qquad
W=G(2,V_5)\cap H'\cap H''\cap Q\subset Z.
$$

Iliev–Manivel work on the ordinary component. The problem's premise that an Iliev–Manivel morphism is available therefore implicitly puts $X$ there; on that component a very general $X$ is certainly general in their sense, and a general hyperplane section has the displayed form. (If one instead took a very general *special* GM fourfold, this would give a second reason why the premise fails: [IM] does not construct the asserted pair.) They naturally identify the six-dimensional spaces $I_2(Z)$ and $I_2(W)$. They write $Y_T\subset\mathbf P(I_2(T))$ for the discriminant sextic and $Y_T^\vee\subset\mathbf P(I_2(T)^\vee)$ for the dual-side sextic.

The relevant result is Section 5.1:

* **Lemma 5.1** proves

  $$
  S_W:=\operatorname{Sing}(Y_W^\vee)\subset Y_Z^\vee.
  $$

* The diagram immediately following Lemma 5.1, with $F_m(W)$ the minimal Fano surface of conics and $F_\iota(W)=S_W$, is

  $$
  \begin{array}{ccccc}
  F_g(W)&\to&F_m(W)=\widetilde S_W&\to&F_\iota(W)=S_W\\
  \downarrow&&\downarrow&&\downarrow\\
  F_g(Z)&\to&\widetilde Y_Z^\vee&\to&Y_Z^\vee .
  \end{array}
  $$

  Thus the middle vertical arrow is

  $$
  f_{\mathrm{IM}}^{[29]}:\widetilde S_W\longrightarrow\widetilde Y_Z^\vee.
  \tag{3}
  $$

* **Proposition 5.2** proves that its image is Lagrangian. Their Theorem 4.13 identifies $\widetilde Y_Z^\vee\to Y_Z^\vee$ with the smooth double cover and records its ramification properties.

In modern GM notation, and specifically in the conventions of FGLZ Appendix A.3, this is

$$
Y_T^\vee=Y_{A(T)^{\perp}},\qquad
\widetilde Y_T^\vee=\widetilde Y_{A(T)^{\perp}},
$$

and

$$
S_W=Y^{\perp,\ge2}_{A(Y)},\qquad
\widetilde S_W=\widetilde Y^{\perp,\ge2}_{A(Y)}.
$$

Hence (3) is unambiguously

$$
\boxed{\;
f_{\mathrm{IM}}^{[29]}:
\widetilde Y^{\perp,\ge2}_{A(Y)}
\longrightarrow
\widetilde Y_{A(X)^{\perp}}.
\;}
\tag{4}
$$

This conversion is not merely our reinterpretation. FGLZ Appendix A.3 explicitly says that the map from the Fano surface of conics on $X$ to $\widetilde Y^{\perp}_{A(X)}$ is the one constructed in [29], and Corollary A.9 states that $q_j$ is compatible with it.

---

### 3. FGLZ already proves the compatibility for the dual numerical class

FGLZ Theorem A.8 gives the two threefold labels:

$$
M^Y_{\sigma_Y}(1,0)\cong
\widetilde Y^{\perp,\ge2}_{A(Y)},\qquad
M^Y_{\sigma_Y}(0,1)\cong
\widetilde Y^{\ge2}_{A(Y)}.
\tag{5}
$$

For a very general fourfold, Guo–Liu–Zhang Theorem 1.1 gives

$$
M^X_{\sigma_X}(1,0)\cong
\widetilde Y_{A(X)^{\perp}},\qquad
M^X_{\sigma_X}(0,1)\cong
\widetilde Y_{A(X)}.
\tag{6}
$$

Observe the two rows are different:

$$
\begin{array}{c|c|c}
\text{class on }Y&\text{class on }X&\text{EPW side}\\ \hline
(1,0)&(1,0)&A^\perp\\
(0,1)&(0,1)&A .
\end{array}
\tag{7}
$$

FGLZ Appendix A.3 then checks, on a conic $C\subset Y$, that

$$
\operatorname{pr}_X\!\left(j_*\operatorname{pr}_Y(I_{C/Y})\right)
\simeq
\operatorname{pr}_X(I_{C/X}),
$$

using their Proposition 2.4 and Guo–Liu–Zhang Lemma 6.1. Since the conic-projection maps to the dual EPW covers dominate the relevant double EPW surfaces, this pointwise check implies:

> **FGLZ Corollary A.9.** For a general GM fourfold $X$ and general hyperplane section $Y$, the categorical morphism
>
> $$
> q_j^{1,0}:M^Y_{\sigma_Y}(1,0)\to M^X_{\sigma_X}(1,0)
> $$
>
> is compatible with Iliev–Manivel Section 5.1. Equivalently, under (5)–(6),
>
> $$
> \widetilde Y^{\perp,\ge2}_{A(Y)}\longrightarrow
> \widetilde Y_{A(X)^{\perp}}
> $$
>
> is $f_{\mathrm{IM}}^{[29]}$.

This is the **dual** case. It is proved, with the stated hypotheses satisfied as above.

By contrast, at the end of Appendix A.4, after constructing the non-dual categorical map

$$
\widetilde Y^{\ge2}_{A(Y)}\longrightarrow\widetilde Y_{A(X)},
$$

FGLZ describe agreement with [29] as an expectation and indicate that a description of $M^X_{\sigma_X}(0,1)$ by sheaves would establish it.

Thus the source itself clearly distinguishes the proved Corollary A.9 from the unproved A.4 expectation.

---

### 4. Why the question cannot be repaired by reading the same symbols differently

One might try to obtain an A.4-typed geometric map by first applying projective or period duality to both sides. This is extra data, not Iliev–Manivel’s construction.

First, Iliev–Manivel’s notation distinguishes $Y_T$ from $Y_T^\vee$; their Lemma 5.1 and the displayed diagram in Section 5.1 use $Y^\vee$ throughout. Section 4.5 does discuss the other EPW covers $\widetilde Y_T$, but it does **not** define a hyperplane-section lift between them for $W\subset Z$. Section 5.2 treats the different incidence of a fivefold containing a fourfold and again maps into a dual EPW cover.

Second, the FGLZ proofs of the two rows of (5)–(6) are different:

* $M^Y_{\sigma_Y}(1,0)\cong\widetilde Y^{\perp,\ge2}_{A(Y)}$ is identified directly with $\mathcal C_m(Y)$, the minimal Fano surface of conics on $Y$.
* $M^Y_{\sigma_Y}(0,1)\cong\widetilde Y^{\ge2}_{A(Y)}$ is identified with $\mathcal C_m(Y_L)$, where $Y_L$ is a **line transform/period dual** of $Y$.
* The non-dual fourfold identification $M^X_{\sigma_X}(0,1)\cong\widetilde Y_{A(X)}$ is obtained in Guo–Liu–Zhang via a Fourier–Mukai equivalence with a period-dual fourfold, not by a pointwise construction on $X$.

A line transform of $Y$ is not canonically specified, and a period-dual fourfold of $X$ need not come with $Y_L$ as a hyperplane section. Even after selecting those partners, applying Iliev–Manivel to $Y_L\subset X_L$ would produce

$$
\widetilde Y^{\ge2}_{A(Y)}\longrightarrow\widetilde Y_{A(X)}
$$

only after the corresponding chosen identifications. Different choices can differ by the covering involutions. Appendix A.4 supplies no normalization that selects one of these transported maps. It only asserts the existence isomorphisms in (2) and then says that agreement with [29] is expected.

Knowing an inclusion of base strata alone would not specify a morphism between the chosen double covers. What the comparison requires is a geometric map on the non-dual covers with the same source and target as $q_j^{0,1}$.

---

### 5. Conclusion

Under the conventions and numerical classes fixed in FGLZ Appendix A.4:

* the Iliev–Manivel morphism of [29, §5.1] is

  $$
  \widetilde Y^{\perp,\ge2}_{A(Y)}
  \longrightarrow
  \widetilde Y_{A(X)^{\perp}} ;
  $$

* FGLZ Corollary A.9 proves that this is the transported morphism $q_j^{1,0}$;
* the morphism constructed in Appendix A.4 is the transported morphism $q_j^{0,1}$,

  $$
  \widetilde Y^{\ge2}_{A(Y)}
  \longrightarrow
  \widetilde Y_{A(X)} ;
  $$

* Appendix A.4 explicitly does not prove it agrees with [29].

Therefore the proposed equality

$$
f_{\mathrm{cat}}=f_{\mathrm{IM}}
$$

is **undefined for the cited Iliev–Manivel construction**. The specified maps have different sources and targets. The correct established statement is the dual equality of FGLZ Corollary A.9. A non-dual comparison would require specifying additional period/line-transform data and rigidifying the isomorphisms; with only the data “the identifications used in Appendix A.4,” no such comparison is defined.

#### Bottom line

$$
\boxed{\text{The stated identifications do not define this equality.}}
$$

If the omission of $\perp$ in the statement was unintentional, then the intended equality **is true** and is precisely FGLZ Corollary A.9. If the non-dual spaces in A.4 were intended, the comparison with Iliev–Manivel remains an unproved expectation in the source and is not supplied by [29] without extra choices.

## Source

Soheyla Feyzbakhsh, Hanfei Guo, Zhiyu Liu, and Shizhuo Zhang, *Double EPW cubes from twisted cubics on Gushel–Mukai fourfolds*, **arXiv:2501.12964v1**, Appendix A.4, final paragraph: “We expect that this morphism coincides with the one in [29].” The surface identification uses Theorem A.8, and the categorical morphism is the one specified in that paragraph via [21, Theorem 5.3].

Reference [29]: Atanas Iliev and Laurent Manivel, *Fano manifolds of degree ten and EPW sextics*, **Annales scientifiques de l’École Normale Supérieure 44 (2011), 393–426**.

[Appendix A.4](https://arxiv.org/html/2501.12964v1#A1.SS4) · [arXiv:2501.12964v1](https://arxiv.org/abs/2501.12964v1)
