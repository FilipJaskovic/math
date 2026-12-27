# Audit of *A sharp rank bound for integral lattices with long shadows*

26 December 2026 · Theorems A–C, the gap theorem and Corollary A.1

## Scope

An independent AI review covered all 17 numbered statements of the
initial draft, the unnumbered arguments and the 13 verification programs
then in use. The reviewers identified three points that needed explicit
hypotheses or notation. We checked the proofs against that review and
the independent Lean development. The sections below distinguish the
scope of the mathematical review, the formal proofs and the finite
checks. There has been no human peer review.

* Theorem C requires a **single shortest lift** partitioned as $a+b+w$.
  Separate choices of witnesses for the two equalities in $u$ do not
  justify the matching argument.
* In §4 the complementary class for the half difference $z$ is
  $[w]-[z]$. The lift on the face is $x-z$. One cannot assume $w-z$
  is shortest.
* Proposition 10.1 assumes that $W$ has **no unit part**, in addition
  to the norm and order identities.

## Dependency and proof checks

- **§1.** Removing a unit line decreases both rank and characteristic
  minimum by one. The lower equality is evenness of the reduction.
  Substitution in a shortest partition works for every shortest
  replacement by averaging all signs. For shell divisibility, lifting
  a binary linear functional to integral coefficients and adding an
  even constant permits a finite binomial expansion. Distinct parts
  have distinct images modulo two by the midpoint argument. Equality
  gives closure of the images, then the four sign patterns refine
  any two parts orthogonally. Each odd factor contributes exactly one
  order of vanishing.
- **§2.** The leading coefficient of the two-part polynomial is a
  positive squared Fischer norm times a power of two. In the four-part
  polynomial divide out the least power before changing variables.
  At each remaining power the leading coefficients have the same sign.
  This bounds the loss of every complementary class whose other part
  retains the total loss. The two-face interpolation polynomial works
  over the complex numbers. For arbitrary weights the two induced
  operators act on finite degree filtrations. A strictly negative net
  shift forces zero trace. The unit-modulus specialization uses conjugate
  weights on the product face.
- **§§3–4.** Restricting the first-layer measure to a part preserves its
  normalization. This proves the bilinear identity without a bivariate
  interpolation. Matching requires total weight one, and allows negative
  weights. The sign-pattern identity fixes signed masses, not fiber sizes.
  On a face of nonzero mass the degree comparison rules out negative
  powers. At exponent zero a third external part supplies the coloring.
  The two vanishing orders precede cancellation of Laurent powers.
  The constant coefficient divided by the common signed mass is a
  finite sum of squares. A nonzero product certifies that a square is
  positive even if the group has a free part.
- **§5.** The projection first restricts to integral coordinates. The
  zero layer and the first layer each give one in the surviving moment.
  If an axis has already become a unit, its sign factor splits off.
  A unit on a closed projection would occur in the remaining leading
  list and its lift would violate closedness, including the inner-product
  conditions in the label group. Each projected part has $2^{|P|}/|J|$
  bit lifts. The extra selector costs twice the covering radius in the
  quotient by the positive labels. A character maximizing the negatives
  satisfies $2t\ge |P|+\dim(J/J_+)$ by averaging over characters trivial
  on a complementary basis. This closes the induction for arbitrary
  sign twists.
- **§6.** The Gaussian transform includes the translation phase
  $\exp(-\pi i s/2)$. At the elliptic point the full series is nonzero
  as a function of $z$. This gives the congruence before normalization
  by the three nonvanishing theta constants. The residual phase is one.
  Negative weight contradicts the maximum principle. At weight two
  the invariant differential has nonzero constant Fourier coefficient,
  contrary to the boundary integral. At weight zero the first term
  determines the coefficient series. The gap of 15 in Corollary 6.3
  requires $u<2k$. The rank-eight argument includes the packing estimate
  and identification of the binary code.
- **§§7–9.** Characteristic parity raises the bound $C(y)\ge-1$ to
  $C(y)\ge0$ in the model. In comparing gluings, the carries cancel.
  Coordinate sign changes realize the allowed syndrome differences.
  Away from equality the bound on circuit lengths assumes $u(b)=u(w)$.
  A minimal character support has quotient dimension one. This splits
  the binary labels into independent components. Equality leaves only
  triangles and singletons. Independent choices of characters on lines
  and planes, followed by finite root choices, exclude the singletons
  and all other labels except possible order three. The trivial ternary
  extension rules out the latter.
- **§§10–11.** On a union of $h$ triangles the quotient cost is $h$.
  Averaging over extensions retains exactly the partial projection on
  $b$. Extra nontrivial planes have higher order, giving the quadratic
  replacement moment. The four-position differences are disjoint across
  blocks. A polynomial of degree $3k$ selects the remaining fiber and
  exhausts the norm with seven axes per block. The two changes of
  partition preserve all required values and identify the same line
  in two frames. Each block contains the integral kernel and all 32
  half masks, so its covolume is one and it splits by integrality.
- **§12.** The explicit quaternion graph uses an odd tensor exponent.
  At threshold three the extension introduces neither units nor new
  norm-three generators. In the exact transfer the binary quotient uses
  the doubly even form, the first row stays fixed, and the lift at
  $2^1$ includes the quadratic correction. For odd exponent, dividing
  by the exponent preserves parity. Multiplication by the order divided
  by a prime and a linear functional detect a nonzero discriminant word
  without increasing support. Diagonal characteristic lifts give equality
  of the minima per copy. At odd primes congruent to one modulo four,
  the initial field code may use pairs. The field count excludes
  weight two separately at length ten. The three threshold constants
  give $28m,20m,16m$ copies for threshold three.
- **§13 and Appendix B.** The proof of Yu's result uses the quotient
  obtained by setting $x=-v$, which imposes $v^2=0$. Puncturing loses
  at most one position of support. The reduction of the two annihilator
  statements uses the previous degree only when that degree is nonnegative.
  A smallest counterexample to the density inequality retains all
  ternary subset sums even after any one position is lost. Thus both
  bits occur above every projected part, a condition needed for the
  cubic multiplier. The projected moment on the second face comes
  from one bit representation per fiber. Its constant value is
  independent of the number of representations. On the first face
  the zero fiber suffices to select a character by averaging. This
  makes one matrix pairing nonzero, and the trace of the product
  is a squared Frobenius norm. Averaging the two degree costs gives
  $Y\le 4t+3e/2$. Independent reviews checked both the fiber argument
  and the trace identity, then the combined proof.
- **§14.** Deletion costs at most $4e$ positions on each of the two
  binary lists. After the first projection the quotient is exactly
  $G/K$. The absolute mean bound for unlisted elements of order two
  uses the fixed components of the full second list. A participating
  pair forces a specific selection and needs a second component.
  Otherwise there are at most two representations in a fixed component.
  In the first ternary choice the density bound counts all positions
  in the remaining span, including those already set aside. An
  earlier calculation with mean $-1/3$ charged $e/4$ where the term
  was $7e/27$. The present mean $-1/4$ gives a cost of $195e/1024$,
  and every position outside the remaining span has mean zero.
  In the second choice the two events of value one on each paired
  support are disjoint. The basis exchanges count disjoint cancellations
  on a single edge. Pairing the isolated leaves absorbs their combined
  value, leaving at most 36 per disjoint tetrahedron. This gives
  gain $10/99$ outside the allowance of three positions per tetrahedron.
  Independent reviews checked both choices, the transfers of the
  positive values, the mixed orders, strictness and the final assembly.
  For the first primitive sum, rounding each coefficient and using
  the signs of one lift forces all remaining coordinates to vanish.
  For the second, the three exclusive coordinates on each tetrahedron
  force coefficient denominators dividing three, while the Gram
  determinant forces them to divide 16. The two packings can overlap.
  Each parity lattice stays in one summand under exact transfer because
  its four norm-three lines generate it and are pairwise nonorthogonal.
  The threshold-three transfer alone also gives both lower bounds.
  At rank $Nn$ a drop below $Nk$ strictly increases $k_U-Cd_U$
  for both constants $C$, since $23C>1$.
- **Appendix A.** The projection kernel is generated by the all-ones
  vector. Each characteristic fiber has a unique shortest lift of sum
  $\pm m$. At even modulus the norm condition is type II and the
  incidence row is tested, since division by two in the residue ring
  is unavailable. Double perpendicularity over a composite modulus
  follows by character orthogonality. Minimize the missing count for
  the lower bound and the deficit for the upper bound. Both minima
  range over admissible codes containing the prescribed incidence
  rows. The inequalities do not require a common minimizer.

## Lean scope

The [project guide](../../lean/FJ/Lattices/LongShadows/) identifies the
theorems. All 155 project modules passed Lean 4.33.0 with warnings as
errors. Fresh replay covered 7,392 declarations in 159 modules including
dependencies. Only `propext`, `Classical.choice` and `Quot.sound` were reachable.

The finite order bound, its forward splitting theorem and the explicit
quaternion transfer are unconditional. Lean uses a one-coordinate
induction with two choices of sign and follows the equality branches.
The paper uses simultaneous projection. Both prove the same bound.
The rank theorem and its equality statement take Proposition 6.1 as
an explicit hypothesis. Even the converse for the model in Lean uses
that estimate to obtain order eleven. The generalized trace bound, the
shell and weight refinements, the exact transfer and the stability
bounds are outside this formalization.
The [companion project](../../lean/FJ/Combinatorics/PartialHadamards/)
covers the fixed-code bound at both parities with the same theta
hypothesis and the type II condition for even moduli. It also covers
extension and optimization at odd moduli. For even moduli the
extension and optimization proofs are in the paper only.

## Attribution and checks

- Checked Elkies's [characterization theorem](https://arxiv.org/pdf/math/9906019) and [Theorem
  1, the table after (11) and the question near the end](https://arxiv.org/pdf/math/9906086).
  Gaulter's [Theorems 4.3 and 4.5 and
  §5](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806607048752132097-1806607048752132097-5824f5c04d77bcf4813c5d60bb191061.pdf)
  cover differences 16 and 24 and the lower bound by orthogonal sums.
- Checked [Nebe and Venkov, Corollary 3.4 and Theorem 3.5](https://doi.org/10.1016/S0022-314X(02)00079-3) for
  the bound and rank-46 equality at minimum at least three, [Gaulter, Theorem
  1.1](https://doi.org/10.5802/jtnb.594) for no units at difference 16, and [Chen, Theorems 1.1
  and 3.2](https://hexagonmath.org/pdf/2612.00122v1) for boundedness in general. The last
  reference uses the Hexagon identifier and version. No claim of priority rests on a negative
  search.
- Checked the four-copy embedding in [Owens and Strle, Proposition
  3.1](https://arxiv.org/pdf/0802.1495), the quaternion graph in [Zarhin,
  §4](https://arxiv.org/pdf/2010.07995v5), and the odd and type I norm statements in
  [Munemasa and Tamura, Lemmas 6(i) and 7(i)](https://arxiv.org/pdf/1006.2414v3).
- Checked [Verheiden, Theorem 4.5, pp.
  22–23](https://thesis.caltech.edu/2899/01/Verheiden_ep_1978.pdf#page=25) against the scan.
  His seven-row completion theorem holds for every order divisible by four. Appendix A
  recovers it in the same generality.
- Checked [Yu, Lemma 6 and Theorem 7](https://arxiv.org/pdf/2510.01300v2)
  in the squarefree algebra. Appendix B gives a proof of the required
  statement with the two degree inductions and quotient elimination.

All required arguments are in the paper. The packing estimate attributed to
[Blichfeldt](https://doi.org/10.1007/BF01454863) is proved in §6.

## Exact checks

The [transcript](CHECKS.txt) covers all 19 programs. The 13 programs
from the initial draft and their outputs remain byte for byte identical.
The tests of single-coordinate branches and subgroup chains also apply
to the longer proof used in Lean.

- [`descent.py`](checks/descent.py) enumerated 51,577 ordered four-part partitions on seven
  examples. [`interpolation.py`](checks/interpolation.py) checked 63,664 splittings, 62,536
  separating polynomials and 293,648 Taylor reconstructions. During development a loop variable
  overwrote the degree at $-1$ in this check. Renaming the exponent corrected the test. The
  proof did not change.
- [`signs.py`](checks/signs.py) checked 66,178 full sign assignments up to a common sign, 320
  further character assignments and 16,384 fourth-root assignments.
  [`measures.py`](checks/measures.py) tested first-layer weights including zero and negative
  entries.
- [`pairs.py`](checks/pairs.py) computed 5,412 polynomials from ordered pairs. It checked 8,542
  vanishing coefficients at the two points and 4,699 support inequalities. The Hamming and
  ternary examples use coordinate forms. Two auxiliary sign models test cancellation without
  assuming the forms come from external parts. They give 80 negative-exponent pairs on four
  faces and 20 canceled faces of exponent zero.
- [`example.py`](checks/example.py) used a separate binary Golay construction. It obtained the
  index by integer elimination and searched the defining congruences directly. There are 4,600
  vectors of norm three and no nonzero shorter vectors. The characteristic search through norm
  15 found 94,208 lifts, all of norm 15. Their degree-11 signed sum in the direction of $w$ is
  7,357,464,576,000.
- [`colors.py`](checks/colors.py) checked 12,096 cross products in 112 oriented triples and all
  128 coordinate subsets in each of two 2,048-point families. Among 480 order computations per
  family, the larger deficit rose by one in 35 branch comparisons.
  [`constants.py`](checks/constants.py) checked the coefficient identities and 131,841 pairs of
  unit counts. The formal scalar data at ranks 72 and 96 and slope 24 violate the intrinsic
  bound for every allowed $u$. The missing information in scalar data is the actual family of
  shortest lifts and its orthogonal parts.
- [`frames.py`](checks/frames.py) checked the five displayed generators and all 1,024 mask and
  syndrome pairs by integer minimization, independently reproducing both shell counts in §7's
  coordinates. It tested all 2,048 possible syndrome differences and an additional exclusion of
  cross-block shifts. The latter is auxiliary. The proof uses the two changes of partition. In
  developing the test, the all-half mask on both eights was initially required to attain $C=0$.
  Its minimum is $2$, and only zero-cost masks contribute to the shortest characteristic count.
- [`labels.py`](checks/labels.py) tested all 32,767 nonempty subsets of the nonzero vectors in
  four binary dimensions, with 3,795 passing the selector on every closed subset. These agreed
  exactly with recognition by independent triangles and singletons. The character test covered
  1,100 parity-compatible chains through length six and 32,767 nonzero even expressions.
- [`leading.py`](checks/leading.py) checked the three twisted orders in 56 cases and the
  projection selector for 1,764 pairs of choices on two blocks.
  [`rotations.py`](checks/rotations.py) recovered the frame in the separate Golay model from
  the first-layer pairs. It checked all 98 ordered double interchanges, using the 275
  norm-three parts of the selected characteristic vector. The recovered masks span all five
  parameters.
- [`transfer.py`](checks/transfer.py) tested 90,858 nonzero inputs to quaternion tensor maps,
  eight tensor cubes, two ternary codes and nonfree examples at moduli 9, 25 and 49.

- [`selectors.py`](checks/selectors.py) tested 297,726 twists of 3,431
  label multisets with repetitions, using exact quotient distances.
- [`discriminant.py`](checks/discriminant.py) checked split-space counts,
  the three volume estimates, 22 small lengths and ten lifted generator
  matrices at nine exponents from 2 to 16, including composite exponents.
- [`shells.py`](checks/shells.py) counted 94,208 and 8,294,400
  characteristic vectors at norms 15 and 23 by generating functions.
  The degree-eleven radial moments have ratio $-45$.
- [`incidence.py`](checks/incidence.py) checked type II examples at
  moduli two and four, including a code at the lower endpoint
  whose rows admit a completion in another code.
- [`gap.py`](checks/gap.py) checked deletion for 3,431 binary multisets,
  circuit means through length 128, 48 simultaneous sign tests,
  15,384 square-root moments and the constants in both gap estimates.
  The basis calculation covered 8,035 simple lists of ternary rank three,
  4,067 with one repeated direction, all 59,598 minimizing bases and
  4,104 positive indices other than leaves. It checked the five
  parameter cases in the table, the paired means, the 234 tetrahedra
  of the plane and the three generators of the embedded lattice.
  On the simple sublists of the plane it also tested 98,333 choices
  of a union of maximal disjoint triples and a residual basis.
- [`ternary.py`](checks/ternary.py) checked the support criterion on
  1,143 ternary lists of rank two and 378 simple lists of rank three.
  It tested every sign monomial on 954 sublists with nonzero squarefree
  coefficient, the cubic multiplier and 115,200 character-weighted lifts.
  In two finite models it evaluated 72 positive traces in two ways,
  allowing cancellation on both faces.

The scripts are finite checks of the arguments. The paper has no
computational hypothesis.

## Release reproduction

Python 3.10.19 and 3.14.4 gave identical 74-line transcripts.
Two clean TeX Live 2026 builds reproduced the same 51-page PDF with
no final LaTeX or BibTeX warnings or bad boxes. All pages were rendered.
The release check matched all 94 label destinations to their source
pages and checked 286 link annotations and 14 distinct external URLs.
