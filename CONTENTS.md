# Manuscript catalogue

<!-- Group papers by subject, newest first. Keep the dated folder and PDF
     filename stable and record releases in history.md. -->

## Combinatorics

### [Completing partial Hadamard matrices via self-dual codes](preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/completing-partial-hadamard-matrices-via-self-dual-codes.pdf)

Filip Jaškovič · 26 December 2026

[PDF](preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/completing-partial-hadamard-matrices-via-self-dual-codes.pdf) · [LaTeX](preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/build/main.tex) · [BibTeX citation](preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/README.md#citation) · [Lean (partial)](lean/FJ/Combinatorics/PartialHadamards/) · [Checks](preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/checks/) · [Audit](preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/AUDIT.md)

At width $4m$ with $m\ge2$, consider a self-dual code modulo $m$ containing the all-ones vector, of type II when $m$ is even. If the code has deficit $d$, it is missing between $8d$ and $23d$ rows, counted up to sign. As the width varies, both bounds are attained for every positive integer $d$. At width 28 a five-row code completes in three prime-index moves, yet every greedy path ends at a maximal incomplete matrix.

The paper gives completion tests and every possible number of completions through ten missing rows. At every sufficiently large order divisible by four, a single family of codes realizes all subsets containing the first row of a $(1/2-o(1))n$-row partial matrix. From the one-row start, every code with the largest possible number of rows has index at least $m^{n/4-o(n)}$. Lean verifies the correspondence between unrestricted shortest paths and flags. For odd $m$ it also verifies the row-retention and positive-move criteria and the lower bound of $8d$ missing rows. The Lean proof of the $23d$ upper bound assumes the theta-series estimate from the lattice paper.

### [Asymptotics of the maximal determinant of a sign matrix in every order](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/maximal-sign-determinants.pdf)

Filip Jaškovič · 26 December 2026

[PDF](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/maximal-sign-determinants.pdf) · [LaTeX](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/build/main.tex) · [BibTeX citation](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/README.md#citation) · [Lean (partial)](lean/FJ/Combinatorics/MaximalDeterminants/) · [Checks](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/checks/) · [Audit](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/AUDIT.md)

Let $D_v$ be the largest absolute determinant of a sign matrix of order $v$. For $j=v\bmod4$, the paper proves $D_v^2/(v-j)^v=C_j+O(v^{-1/4+o(1)})$ with $(C_0,C_1,C_2,C_3)=(1,2,4,4\cdot11^6/7^7)$. The limits in classes two and three answer [Problem 7 of Egan, Kotsireas, London and Ó Catháin](https://arxiv.org/pdf/2610.27175v3#page=11).

At sufficiently large orders attaining the Barba bound, the paper determines the nine largest distinct absolute determinants. For $4\mid v$ and $v\ge1024$ it classifies all sign matrices with absolute determinant at least $(1-4/v)v^{v/2}$. It also constructs near-optimal matrices for which even the best $c_*v^{3/2}/\log v$ entry changes can reduce the determinant deficit by at most a constant factor. Lean verifies the four upper bounds and the classification for multiples of four. The matching asymptotic lower bounds are proved on paper.

### [Hadamard orders and amicable pairs in an iterated logarithm of doublings](preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/hadamard-orders-and-amicable-pairs.pdf)

Filip Jaškovič · 26 December 2026

[PDF](preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/hadamard-orders-and-amicable-pairs.pdf) · [LaTeX](preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/build/main.tex) · [BibTeX citation](preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/README.md#citation) · [Lean (partial)](lean/FJ/Combinatorics/HadamardOrders/) · [Checks](preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/checks/) · [Audit](preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/AUDIT.md)

For every positive odd $m$, at most $2\log^*m+O(1)$ doublings give a symmetric Hadamard matrix and hence an ordinary one. At most $8\log^*m+O(1)$ give an amicable skew and symmetric pair. For almost all lengths the paper also determines, up to an additive constant, the least log-width attainable by each of two sets of packet rules.

The [Lean formalization](lean/FJ/Combinatorics/HadamardOrders/) verifies the packet rules, finite fields and matrix constructions given the primes, packet derivations and graph partitions supplied by the paper.

[Theorem catalogue](lean/formalization.yaml)

## Coding theory and lattices

### [A sharp rank bound for integral lattices with long shadows](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/a-sharp-rank-bound-for-integral-lattices-with-long-shadows.pdf)

Filip Jaškovič · 26 December 2026

[PDF](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/a-sharp-rank-bound-for-integral-lattices-with-long-shadows.pdf) · [LaTeX](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/build/main.tex) · [BibTeX citation](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/README.md#citation) · [Lean (conditional)](lean/FJ/Lattices/LongShadows/) · [Checks](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/checks/) · [Audit](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/AUDIT.md)

Let $s$ be the least characteristic norm of a positive definite integral lattice of rank $n$. After the unit lines are removed, the rank is at most $23(n-s)/8$. Equality holds precisely when the reduction is an orthogonal sum of shorter Leech lattices. In particular, the maximum reduced rank for unimodular lattices with $s\ge n-8k$ is $23k$ for every integer $k\ge0$.

If the reduction is nonzero and has no vectors of norm three, its rank is strictly less than $(23-1/6)(n-s)/8$. Lean proves the finite order bound, the splitting argument and the transfer inequality. The rank theorem in Lean takes the theta estimate of Proposition 6.1 as an explicit hypothesis.

### [A sharp length bound for binary self-dual codes with long shadows](preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/a-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows.pdf)

Filip Jaškovič · 26 December 2026

[PDF](preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/a-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows.pdf) · [LaTeX](preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/build/main.tex) · [BibTeX citation](preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/README.md#citation) · [Lean (Theorems A and B verified)](lean/FJ/CodingTheory/BinaryShadows/) · [Checks](preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/checks/) · [Audit](preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/AUDIT.md)

Let $k\ge0$ be an integer. A binary self-dual code of length $n$ with shadow minimum at least $(n-8k)/2$ has at most $22k$ coordinates after repetition pairs are removed. Equality holds precisely when the reduction is a direct sum of $k$ copies of the shorter binary Golay code. At length $22k-2$, the same shadow bound allows one reduced code for $k=1$ and two for every $k\ge2$, up to coordinate permutation.

For a reduced self-orthogonal code $C$, the covering radius satisfies $22R(C^\perp)+3(n-2\dim C)\le7n$. Equality allows length-four repetition blocks as well and determines a unique farthest coset. Lean proves both sharp bounds and their equality cases without extra hypotheses.

## Set theory

### [Three extendible cardinals and the HOD conjecture](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/three-extendible-cardinals-and-the-hod-conjecture.pdf)

Filip Jaškovič · 29 December 2026

[PDF](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/three-extendible-cardinals-and-the-hod-conjecture.pdf) · [LaTeX](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/build/main.tex) · [BibTeX citation](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/README.md#citation) · [Audit](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/AUDIT.md)

From two extendible cardinals, the [Berkeley Inner Model Theory Group’s construction](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) and a transfer argument give a transitive set model of ZFC with a supercompact cardinal in which the HOD hypothesis fails. Three suffice for such a model with an extendible cardinal.

The proof uses the club filter at a single regular cardinal. A countable set of ordinals chosen before Woodin’s forcing witnesses the failure of HOD covering in the resulting rank. The argument avoids the class iteration and the computation of successors of singular cardinals in the proof of Berkeley’s Theorem 3.11.

### [The Partition Principle does not imply uniqueness of cardinal sums](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf)

Filip Jaškovič · 12 December 2026

[PDF](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf) · [LaTeX](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/build/main.tex) · [BibTeX citation](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/README.md#citation) · [Lean (main results verified)](lean/FJ/SetTheory/PartitionPrinciple/)

Relative to the consistency of ZF, uniqueness of cardinal sums lies strictly
between the axiom of choice and the Partition Principle. The counterexample
already occurs for a partition whose fibres are all equipotent to the index set.

The [Lean formalization](lean/FJ/SetTheory/PartitionPrinciple/) constructs
a model of Theorems A and B with $B=\mathcal P(\omega_1)$. In this model,
Theorem 15.4 gives the interval of possible sums for a fixed index set
and prescribed summand cardinalities. A second model satisfies
uniqueness without choice. [Appendix A](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/build/sections/a-formal-countermodel.tex)
distinguishes the first-order consistency proofs in Lean from the
proof translation in §17.

[Theorem catalogue](lean/formalization.yaml) · [Comparator challenges](lean/ComparatorChallenges/PartitionPrinciple/)
