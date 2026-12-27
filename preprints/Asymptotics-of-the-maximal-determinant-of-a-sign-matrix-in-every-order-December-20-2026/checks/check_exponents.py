"""Rational endpoint checks for the estimates. There is no floating-point tolerance."""

from fractions import Fraction as F

from check_seeds import check


def weighted_dimensions():
    # (power of log V, power of log log V), in lexicographic order.
    z = (F(2, 3), F(1, 3))
    min_y = (F(2, 3), F(3, 2))
    min_t = (F(2, 3), 2)
    check(z < min_y < (min_t[0], min_t[1]-F(1, 4)) < min_t,
          "logarithmic sums for both scales")
    check(2*F(3, 5) > 1 and 2*F(1, 4) < 1, "upper length and Riemann range")
    check(3*min_y[0]-2 == 0 and 3*min_y[1] == F(9, 2) > 4,
          "integer Mellin saving dominates the divisor and modulus costs")
    check(0 < F(1, 5) < 1-z[0] < min_t[0], "width tolerance and prime saving")
    check(20*F(1, 3) > 3, "prime factor truncation via log(3/2) >= 1/3")
    check(1 < F(20, 11) < F(21, 10) < 3, "support of the limiting measure")
    check(0 < F(1, 4) < F(1, 2) < 1, "Fourier tail and shifted prime")
    print("  Weighted dimensions, shifted primes and logarithmic sums")


def strip():
    # Vinogradov iteration. The exponent identities are affine in s and eta.
    for k in (2, 3, 5, 10, 30, 60):
        K = k*(k+1)//2
        for s in (k, 30*k*k-k):
            for eta in (F(0), F(K)):
                power = F(2*s+k*(k-1)//2, k) + k + (1-F(1, k))*(2*s-K+eta)
                check(power == 2*(s+k)-K+(1-F(1, k))*eta, "iteration")
            # With s = kt, Bernoulli gives 1-(1-1/k)^t <= t/k.
            check(2*(s+k)-F(K*s, k*k) >= 2*k, "recursion dominates exceptional tuples")

    # k <= 62 lambda, k+1 <= 64 lambda, lambda >= 1/2.
    check(F(20+2*21) == 62 and F(20*3, 2) == 30, "degree endpoints")
    check(F(62*64, 2) * F(3, 8)**29 < F(1, 10**8), "defect using exp(1) > 8/3")
    shift = F(1, 100)+2*F(45, 100)
    check(shift == F(91, 100) and (1-shift)*20 > 1, "endpoints and Taylor remainder")
    # On the whole block 2 <= j/lambda <= 8 check all three terms of the norm bound.
    for ratio in (2, 8):
        alpha = F(1)-F(99, 100)*ratio
        lower = F(1)-F(1, 10)*ratio
        size = F(45, 100)*ratio
        check(alpha <= -F(98, 100) and lower > F(19, 100) and size > F(89, 100),
              "phase block endpoints")
        check(min(-alpha, lower, size) > 2*F(8, 100), "saving per power")
    check(2*F(8, 100)-F(45, 100*10**8) > F(1, 10), "net phase saving")
    z = (F(2, 3), F(1, 3))
    check((1-z[0], 1-z[1]) < z, "k log k versus log N")
    check((2*z[0]-2, 2*z[1]) == (-z[0], 1-z[1]), "local shift in the Dirichlet series")
    check(3-4/F(11, 10) < 0, "trigonometric contradiction")
    check(F(1975, 1000)**2 + F(1, 20)**2 < F(1985, 1000)**2, "disk count cover")


def ordinary():
    for h in range(1, 65):
        m = 4*2**h
        n = 4*m+16
        weights = [1]+[2**a for a in reversed(range(h)) for _ in range(2)]+[1]*6
        check(len(weights) == 2*h+7 and 2*sum(weights) == m+10, "geometric dimensions")
        z, radius, height = n-2*sum(weights), 2*m+5, 2*m+6
        check(z == 3*m+6 and z-radius == m+1, "last cell and prime window")
        check(z-height == m and 2*height-z == m+6, "factor partition")
        check(height-radius == 1 and 2*(z-height) < height, "Fourier tail and prefixes")
        available = 0
        for power in sorted((weights+weights)[1:]):
            check(power <= available+1, "complete sequence of dimensions")
            available += power
        check(available == m+9 > 2*height-z+1, "two rounded target products")
        check(F(1, 4)-F(m, n) == F(4, n) < F(1, m), "strict ordinary power")
        scale = n
        for i, d in enumerate(weights):
            scale -= 2*d
            eta = m+d
            L = 3*F(m, 2)+3 if i == 0 else m+d+1
            check(scale >= z+4*(d-1), "tail of the dimensions")
            check(d-eta == -m and scale > L > eta, "squared width cost and cell sizes")
            check(2*d+2*L-scale <= -m-6*(i == 0), "extra square and scale cost")
    check(4*F(45, 100) > 1, "capacity for the residual demands")


def stages(J, growing):
    """Check all inequalities, with the variable design or the fixed input."""
    gamma = [3**i for i in range(J+1)]
    M = 2*gamma[J-1]
    delta = (2**J-4)*M
    beta = delta+3*M if growing else 0
    h = [delta+4*M-beta] + [3*2**(i-1)*M for i in range(1, J+1)]
    losses = [4*M] + [3*2**i*M+2*gamma[i-1] for i in range(1, J+1)]
    S = beta+sum(h)
    rho = 2*delta+4*M
    check(S == 4*delta+13*M and delta >= 4*M, "target scale")
    check(F(delta, S) == F(2**J-4, 4*2**J-3) < F(1, 4), "strict exponent")
    check(F(1, 4)-F(delta, S) == F(13, 4*(4*2**J-3)), "distance from the quarter")
    if growing:
        check(beta > delta and 2*beta-rho == 2*M, "seed floor and linearization slack")
        for K in (8, 32, 128):
            for G in (16, 16**4):
                for nu in (3, 5, 11, 25):
                    P = K*G*nu
                    m = 2*P*(P-1)-K
                    check((2*P-1) % (4*K*G) == 2*K*G-1, "odd time progression")
                    check((2*P-1)**2-2*m == 2*K+1 and m % K == 0, "integer target substitution")
    check(beta < rho and S >= 3*delta, "optional weight and final scale")
    k = [e//g-2 for e, g in zip(h[:-1], gamma[:-1])]+[1]
    weight = gamma[:-1]+[h[-1]-2*gamma[-1]]
    total = beta+sum(n*w for n, w in zip(k, weight))
    check(total == 2*rho+M//2+1, "total second moment weight")
    check(weight[-1] == 3*delta//2+3*M and 4*weight[-1] >= S,
          "one large prime on the last lift")
    # Reserve one of the penultimate factors. Check the full integer interval
    # of achievable sums without enumerating the individual primes.
    capacity = 0
    for i in range(J):
        copies = k[i]-(i == J-1)
        check(copies >= 2 and gamma[i] <= capacity+1, "no gap in possible sums")
        capacity += copies*gamma[i]
    check(capacity+beta > rho and gamma[J-1] == M//2, "reach after distinguishing the prime")
    check(total-M//2-rho == rho+1, "two exact moment products")
    left = rho-beta
    for i in reversed(range(J)):
        left -= min(k[i]-(i == J-1), left//gamma[i])*gamma[i]
    check(left == 0, "constructive integer split")
    check(sum(k)+int(growing) <= S <= 4*6**J, "factor count and size of the finest scale")

    list_size, parameter, size = 0, 0, beta
    for i, (e, g, n, w) in enumerate(zip(h, gamma, k, weight)):
        check(e == 2*g+n*w and n > 0, "integral number of planes")
        if 0 < i < J:
            check(n+2 == 2**i*3**(J-i), "prime count")
        check(w >= g and g-list_size == 1, "strict list slack")
        if i != J:
            check(max(2*g, 2*w, parameter, list_size) == 2*g, "summand count")
            parameter, list_size = 4*g, list_size+2*g
        if i:
            defect = e+g+8*gamma[i-1]-2*size
            check(defect <= -2*delta, "error copies on retained frequencies")
            check(-2*delta-defect == (2+3*2**(i-1))*M-11*gamma[i-1], "exact error slack")
        size += e
        loss = 2*size-rho if i == 0 else 2*e+2*gamma[i-1]
        check(loss == losses[i] and size-delta >= loss, "stage rounding")
        if i:
            check(size-delta-loss == M-2*gamma[i-1], "slack formula")
            check(loss > losses[i-1], "increasing remainders")
        if i != J:
            check(loss > 2*g, "mesh smaller than remainder")
            check(2*size-loss >= 2*delta, "compression and change to uniform constants")

    xi, eta = gamma[-1], 3*delta+6*M
    mean = losses[-1]-4*xi
    local = 2*size-4*xi
    check((xi, mean, local) == (3*M//2, 3*delta+7*M, 8*delta+20*M), "free cells")
    check(1 < eta < mean < local, "prime pair and widths")
    check(1 < 2*xi <= eta-2*delta, "variation in both lists")
    check(local >= 8*delta and 2*size-losses[-1] >= 2*delta, "ordinary error and final scale")


def multipliers():
    # The penultimate prime has logarithm at least a constant times L^(13/15).
    log_pivot = 1-F(1, 3)*F(2, 5)
    check(2**5 < 6**2 and log_pivot == F(13, 15), "logarithmic scale of the pivot")
    check(3*log_pivot-2 == F(3, 5) > F(1, 3) > F(1, 200), "two prime savings")
    check(-2+1 < -F(1, 3), "factor count versus the last prime saving")
    check(16 == 2**4 and F(4, 3)*F(2, 5) < F(3, 5) < F(2, 3),
          "iterated packet widths versus the minimum scale")
    check(F(13, 16) < 1, "final exponent")
    # Divide by M for general J. For stage i>=1 put
    # y=2^(i-1)>=1, r=2*gamma_(i-1)/M in [0,1]. Check affine slacks
    # at both endpoints of r, the minimum y and its direction of growth.
    def interior(y, r):
        loss = 6*y+r
        return (1+6*y-loss, loss-3*r, loss-4, loss-(3*y+r/3))

    for r in (F(0), F(1)):
        lo, hi = interior(1, r), interior(2, r)
        check(hi[0] == lo[0] == 1-r, "all rounding slacks")
        check(all(0 < a <= b for a, b in zip(lo[1:], hi[1:])), "all steps and increases")
    check(11 < 5*18 and F(11, 2) < 2+3*2, "all errors at i=1 and at i>=2")

    # Here d=Delta/M>=4. All final slacks are affine in d.
    def final(d):
        xi, eta = F(3, 2), 3*d+6
        size, last = 4*d+13, 3*d+13
        mean, local = last-4*xi, 2*size-4*xi
        beta, rho = d+3, 2*d+4
        check((mean, local) == (3*d+7, 8*d+20), "final order powers")
        remaining = size-3*xi
        check(remaining == 2*rho+F(1, 2), "exact pivot weight")
        return (remaining-(3*d/2+3)-rho, rho-beta, 2*beta-rho, beta-d, size-3*d,
                local-8*d, mean-eta, local-mean, eta-2*xi-2*d, 2*size-last-2*d)

    check(all(0 < a <= b for a, b in zip(final(F(4)), final(F(5)))), "all schedule slacks")
    for J in range(3, 65):
        for growing in (True, False):
            stages(J, growing)
    print("  Quarter schedule, variable seed, moment allocation, rounding and border costs")


def widths():
    # log R = sqrt(k L log L). At the permitted extreme k^3 <= L/(log L)^2
    # the squared ratios to both adjacent scales are at most 1/log L.
    check(3*F(2, 3)**3+F(1, 3)**3 == F(25, 27) < 1, "packet recurrence")
    check(F(5, 4)-3 < -F(3, 2) and 3-2*F(3, 4) < 2,
          "singular-series majorant at small and large primes")
    check(F(33, 100)*F(99, 100) > F(3, 10)
          and 1-2*F(34, 100) > F(1, 4)
          and (1-2*F(33, 100)*F(99, 100))/F(99, 100) < 1,
          "singular-integral box")
    for r in range(3, 20):
        check(F(1, 4*r) >= F(1, 2*8**(r-2)), "derivative induction")


def main():
    weighted_dimensions()
    strip()
    ordinary()
    widths()
    multipliers()
    print("Exponent checks passed")


if __name__ == "__main__":
    main()
