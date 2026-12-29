# Mathematics

This repository contains mathematical manuscripts and Lean formalizations on problems of particular interest to me or on problems I have selected to evaluate the mathematical capabilities of frontier AI models. The work was carried out primarily by these models.

My involvement was largely limited to selecting the problems and steering the models when necessary. By steering, I mean things like suggesting approaches, pointing out when a model is on the wrong track, or asking it to explore specific ideas further, etc.

[**Release history**](history.md) · [Manuscript catalogue](CONTENTS.md) · [Lean library](lean/)

## Selected work

| Paper | Result | Links |
| --- | --- | --- |
| [The Partition Principle does not imply uniqueness of cardinal sums](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf) | ZF models separating PP, unique cardinal sums, and AC | [Source](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/) · [Lean (main results verified)](lean/FJ/SetTheory/PartitionPrinciple/) · [History](history.md#december-17-2026) |
| [Three extendible cardinals and the HOD conjecture](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/three-extendible-cardinals-and-the-hod-conjecture.pdf) | Three extendible cardinals suffice for a transitive set model of ZFC in which there is an extendible cardinal and the HOD hypothesis fails | [Source](preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/) · [History](history.md#december-29-2026) |
| [A sharp rank bound for integral lattices with long shadows](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/a-sharp-rank-bound-for-integral-lattices-with-long-shadows.pdf) | A reduced lattice of rank $n$ with characteristic minimum at least $n-8k$ satisfies $n\le 23k$, with equality exactly for orthogonal sums of $k$ shorter Leech lattices | [Source](preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/) · [Lean (conditional)](lean/FJ/Lattices/LongShadows/) · [History](history.md#december-27-2026) |
| [Asymptotics of the maximal determinant of a sign matrix in every order](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/maximal-sign-determinants.pdf) | All four classical bounds are sharp up to relative error $O(v^{-1/4+o(1)})$ | [Source](preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/) · [Lean (partial)](lean/FJ/Combinatorics/MaximalDeterminants/) · [History](history.md#december-27-2026) |

The Lean proof of the lattice bound assumes the theta-series estimate proved in Proposition 6.1 of the paper. See the [manuscript catalogue](CONTENTS.md) for the scope of each formalization and the [release history](history.md) for announcements.
