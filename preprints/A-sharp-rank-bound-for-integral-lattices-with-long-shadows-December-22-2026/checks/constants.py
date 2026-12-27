"""Check the linear identities and the edge cases of the induction."""

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")


def basis(n):
    for i in range(n):
        yield tuple(int(i == j) for j in range(n))


def check():
    # Compare coefficients, without assuming any inequalities on the inputs.
    for R, B, r1, r, sigma in basis(5):
        D = sigma + 2 * r
        assert 3 * R + B - r1 - 2 * D == (3 * (R - r) - 2 * sigma) + (B - r1 - r)
    for r0, r1, r, A, B, D in basis(6):
        first = 3 * r0 - r1 - A
        second = 3 * r1 - r - B
        last = 6 * r + r1 - 2 * D
        assert 15 * r0 - 2 * (A + B + D) == (
            2 * first + 2 * second + last + 5 * (r0 - r1) + 4 * (r0 - r)
        )
    for n, k, u in basis(3):
        s = n - 8 * k
        assert 2 * (23 * k - n) == (15 * u - 2 * s) + 15 * (2 * k - u)
    counts = 0
    for m in range(513):
        for j in range(m + 1):
            first, second = 2 * j, 1 + 2 * (m - j)
            assert first + second == 2 * m + 1 and max(first, second) >= m + 1
            counts += 1
    # Equality in the rank-23 construction and its orthogonal powers.
    for k in range(513):
        n, s, sigma = 23 * k, 15 * k, 11 * k
        assert 2 * sigma == 3 * s - n and 15 * sigma == 11 * s
        r0 = r1 = r = 2 * k
        A = B = 4 * k
        D = 7 * k
        assert A + B + D == s and 2 * D == 6 * r + r1
        assert A == 3 * r0 - r1 and B == 3 * r1 - r
    for n, k in ((72, 3), (96, 4)):
        assert n == 24 * k
        assert all(2 * (n - 8 * k) > 15 * u for u in range(2 * k + 1))
    print(
        "Linear identities, unit counts",
        counts,
        "rank-23 sums through 512 copies, formal exclusions at 72 and 96",
    )


if __name__ == "__main__":
    check()
