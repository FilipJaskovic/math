# [Hadamard orders and amicable pairs in an iterated logarithm of doublings](hadamard-orders-and-amicable-pairs.pdf)

Filip Jaškovič · 26 December 2026

[PDF](hadamard-orders-and-amicable-pairs.pdf) · [LaTeX](build/main.tex) · [Lean (partial)](../../lean/FJ/Combinatorics/HadamardOrders/) · [Checks](checks/) · [Audit](AUDIT.md)

Let $\ell(m)$ count the base-two logarithms needed to reach at most two.
For every positive odd $m$, at most $2\ell(m)+O(1)$ doublings give a
symmetric Hadamard matrix and hence an ordinary one. At most
$8\ell(m)+O(1)$ doublings give an amicable pair consisting of a skew
and a symmetric Hadamard matrix. Every larger exponent also works.

The proof constructs [packets](build/sections/packets.tex) of exact
length $n$ at log-width $3\ell(n)+O(1)$ for every $n$ and $2\ell(n)+O(1)$
with at most $O(X^{1-10^{-12}})$ exceptions up to $X$. To avoid the
exceptional lengths we vary [five](build/sections/bands.tex) or
[seven](build/sections/seven.tex) lengths while keeping the odd part
fixed. Linear forms in primes supply the choices. A graph decomposition
combines the resulting matrices.

The [counting theorem](build/sections/counting.tex) concerns the cost
of a derivation by the packet rules. Put $d=1$ with pairing and $d=2$
for Kolpakov's original rules. For fixed $0<\varepsilon<1$ the number
of lengths reached up to $X$ rises from at most $X^\varepsilon$ to at
least $X^{1-\varepsilon}$ within bounded distance of $d\ell(X)$.
For almost all $n$ the least cost is $2d\ell(n)+O(1)$.

## Verification

The [Lean 4.33.0 formalization](../../lean/FJ/Combinatorics/HadamardOrders/README.md)
checks the packet rules, arithmetic recovery from the two representations,
the finite fields, the matrix transfers and both assemblies. For the
universal bounds it takes the primes, packet derivations and graph
partitions as inputs. The paper proves their simultaneous existence,
the analytic estimates and the counting theorem. The [finite checks](checks/check.py)
include the exhaustive computation used only for the local minimality
result in [Appendix A](build/sections/minimum.tex).

## Citation

```bibtex
@misc{Jaskovic2026HadamardOrders,
  author = {Jaškovič, Filip},
  title  = {{Hadamard} orders and amicable pairs in an iterated logarithm of doublings},
  year   = {2026},
  month  = dec,
  note   = {Preprint, 26 December 2026},
  url    = {https://github.com/FilipJaskovic/math/blob/main/preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/hadamard-orders-and-amicable-pairs.pdf}
}
```

## Build and verify

Run from this directory with TeX Live, the [pinned Lean toolchain](../../lean/lean-toolchain)
and Python 3.10 or later. The proofs and checks use only their standard libraries.
Keep the repository layout intact. The Python checks read the printed tables in
`build/sections/` and compare them with data in
`../../lean/FJ/Combinatorics/HadamardOrders/`.

```sh
(cd build && latexmk -pdf -halt-on-error main.tex)
../../lean/check.sh --replay FJ.Combinatorics.HadamardOrders
python3 -B checks/check.py --full
```

The first command writes `build/main.pdf`. The second builds in a fresh
directory with warnings as errors, checks the proof dependencies and
runs `leanchecker --fresh`. The last command includes the largest row
comparisons. Omit `--full` for the shorter suite.
