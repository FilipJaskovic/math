# Audit of *Three extendible cardinals and the HOD conjecture*

29 December 2026 · [Paper](three-extendible-cardinals-and-the-hod-conjecture.pdf) · [Source](build/main.tex)

## Scope

The [Berkeley Inner Model Theory Group](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf#page=18) gives the refutation in Theorem 3.11. This paper uses the group’s canonical model. It replaces the final class iteration and the argument using successors of singular cardinals with a calculation at one regular cardinal and an application of Woodin’s set forcing. Section 4 gives a separate argument for the finite large-cardinal assumptions.

The checks were carried out with OpenAI Codex. They cover the deductions from the cited theorems and the hypotheses needed where those theorems are used. They do not establish Berkeley’s construction or Woodin’s preservation theorem independently. The paper has had no human peer review or formal verification.

## Proof checks

**Lemma 1.1.** All pressing down and intersections of clubs take place in the ambient universe $V$. At each coordinate the full fibre in $K$ matters. Its intersection with $S$ can be stationary in $V$ even though $S$ is unavailable in $K$. A second argument passes from regularity on the intersection of $S$ with a club to regularity on an ordinary club. The proof of the strong limit property uses fewer than $\rho$ membership tests at a time.

**Theorem 2.1.** The deciding clubs can lie outside $N$. Closure under countable sequences of ordinals below $\rho$ identifies the domain of the club filter and puts the cofinal sequences into the rank $W$. Apply the club argument once to $K=\mathrm{HOD}^N$. Weak homogeneity decides membership in any ordinal relation from $H=\mathrm{HOD}^W$. Ordinal definability of the order makes the relation ordinal definable in $N$. The possible counterexamples to regularity and the strong limit property are coded by such relations. Neither preservation of $\rho$ as a cardinal nor the presence of the ambient club in $H$ is needed.

For a fixed $\kappa<\rho$, choose $\xi>\kappa$ in the club of $K$-inaccessibles with $\mathrm{cf}^V(\xi)=\omega$. Every strictly increasing cofinal $\omega$-sequence there works in all the extensions in the theorem. The sequence belongs to $W$. A cover in $H$ would have to be unbounded in $\xi$ after intersection with $\xi$.

**Corollary 3.1.** [Aguilera, Bagaria and Lücke, Theorem 6.6(i)–(iii)](https://arxiv.org/pdf/2411.11568v4#page=36) gives homogeneity, definability over the ground rank and preservation of each lower supercompact or extendible in the resulting ZFC rank. The paper uses the theorem as stated. Its authors give a proof sketch. [Goldberg’s Theorem 2.2](https://math.berkeley.edu/~goldberg/Slides/VIMT.pdf#page=1) implies that the HOD hypothesis gives $\kappa$-cover when $\kappa$ is strongly compact. The cover would have size below $\kappa$ in $W$ and hence in $H$, as an injection in $H$ from $\kappa$ would still exist in $W$.

**The estimate in the covering argument.** In [the tutorial, p. 2](https://math.berkeley.edu/~goldberg/Slides/VIMT.pdf#page=2), the first inequality in the bound on the reflecting indices can be weakened. Work in $W$ and assume the HOD hypothesis. For a sufficiently large regular $\delta$, choose a partition in $H$ of $E^\delta_\omega$ into $\rho$ stationary pieces. This uses a $\delta$ witnessing the hypothesis above $(2^{|\rho|})^H$, with reindexing in $H$. Let $j:W\to M$ be a strong compactness embedding for $\delta$, so $\delta^{\ast}=\sup j[\delta]$ has $M$-cofinality below $j(\kappa)$. Let $R$ be the set of indices of the image partition whose pieces are stationary in $\delta^{\ast}$ in $M$. Continuity at countable cofinality gives $j[\rho]\subseteq R$. The pieces are disjoint, so their first intersections with a single club in $M$ of order type $\mathrm{cf}^M(\delta^{\ast})$ give an injection. Thus

$$
|R|^M\leq\mathrm{cf}^M(\delta^{\ast})<j(\kappa).
$$

This is the argument in [Goldberg, proof of Proposition 2.3, Case 2](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf#page=5). It suffices since $R\in\mathrm{HOD}^M$ and $j(x)=j[x]\subseteq R$ for each $x\subseteq\rho$ of size below $\kappa$ in $W$. Elementarity supplies the cover in $H$. The strict first inequality printed in the tutorial does not hold in general. For example, take partition length $\delta$ and a supercompactness embedding with $j[\delta]\in M$. Then $j[\delta]$ has order type $\delta$ and is cofinal in $\delta^{\ast}$, giving $\mathrm{cf}^M(\delta^{\ast})=\delta$ and $|R|^M\geq\delta$.

**Section 3.** In addition to Berkeley’s standing assumption of a proper class of supercompacts, take three extendibles $\varepsilon<\kappa<\delta$. Berkeley’s Proposition 2.4 and Theorem 2.8 supply the local hypotheses. Theorem 3.7 supplies norm cover and approximation at $\varepsilon$. Theorem 3.9 then applies to both larger extendibles. This proof works independently of Lemma 4.2. The generic extension contains the stated rank model. Shoenfield absoluteness gives a transitive set model in $V$ without prescribing its height or the ordinal witnessing extendibility.

**Lemma 4.2.** In comparing $R=j(N)$ and $N\cap M$, use approximation in $M$ for $R$ and in $V$ for $N$. Closure puts the intersection of the elementary substructure with the appropriate rank of $R$ into $M$ first. For a small test $\sigma$, only $\sigma\cap X$ has to belong to $X$. The test itself witnesses the existence of an internal small superset, so elementarity gives one in $X$. The two collapse maps agree on the common part of their domains. The rank induction then recovers each required approximation by an inverse image. The final two checks concern the graph of the restricted embedding and closure under functions from $N_\alpha$ in $N$.

**Theorem 4.1.** With a proper class of supercompacts, the least of the chosen extendibles supplies approximation, and a second extendible is needed in this argument only for the extendible conclusion. To dispense with the class premise, perform the construction in $V_\Gamma$ at a further extendible. Normal fine measures of the required ranks are in $V_\Gamma$. For each lower instance of extendibility, reflect a witness together with its target along the restriction of an embedding with critical point $\Gamma$. The resulting transitive set model satisfies the same theory in $V$. The paper gives sufficient assumptions and makes no optimality claim.

## Source versions

The [Berkeley preprint](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) is a changing document. All theorem numbers here refer to the 20-page version dated 27 December 2026. Its SHA-256 digest is `41abe6ad546c32e596753f92647d016eeaa100c7f45832254cbe29635da79f27`.

The covering obstruction has earlier forms in [Woodin’s proof of Theorem 3.39](https://doi.org/10.1017/bsl.2016.34), [Goldberg’s proof of Theorem 2.2](https://math.berkeley.edu/~goldberg/Slides/VIMT.pdf#page=2) and [Goldberg and Sargsyan’s proof of Proposition 3.12](https://arxiv.org/pdf/2610.19088v1#page=12). The transfer argument adapts [Hamkins](https://arxiv.org/pdf/math/0307229v2) and [Usuba](https://arxiv.org/pdf/1904.00895v4#page=9). Berkeley’s Theorem 3.10 announces general downward absoluteness. The paper uses their Theorem 3.9 for extendibility and proves the supercompactness transfer it needs in Lemma 4.2.
