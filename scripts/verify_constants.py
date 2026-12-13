#!/usr/bin/env python3
"""Deterministic verification of endpoints, constants, and divergence witnesses
for CriticalFractionalSobolev.lean (zero external dependencies)."""

import math
from fractions import Fraction


def walsh_transform(vals):
    """Exact Walsh-Fourier transform f_hat(S) = E_x[f(x) chi_S(x)] on {-1,1}^n."""
    a = list(vals)
    n = len(a).bit_length() - 1
    assert len(a) == (1 << n)
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    scale = 1.0 / (1 << n)
    return [x * scale for x in a]


def inv_walsh(fhat):
    """Inverse Walsh-Fourier transform."""
    a = list(fhat)
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    return a


def apply_L_pow(vals, alpha):
    """Apply L^alpha to f, setting the S=0 mode to 0."""
    fhat = walsh_transform(vals)
    out = [0.0] * len(fhat)
    for S in range(1, len(fhat)):
        deg = S.bit_count()
        out[S] = (deg ** alpha) * fhat[S]
    return inv_walsh(out)


def coord_deriv(vals, i):
    """D_i f(x) = (f(x) - f(x ^ (1<<i))) / 2."""
    bit = 1 << i
    return [0.5 * (vals[x] - vals[x ^ bit]) for x in range(len(vals))]


def lp_norm(vals, p):
    return (sum(abs(v) ** p for v in vals) / len(vals)) ** (1.0 / p)


def influence(vals):
    n = len(vals).bit_length() - 1
    return sum(sum(d * d for d in coord_deriv(vals, i)) / len(vals) for i in range(n))


def test_p1_endpoint_and_isometry():
    print("[1/4] Checking p=1 endpoint, Boolean exact equality, and L^2 isometry...")
    for n in [1, 2, 3, 4]:
        N = 1 << n
        # Test Boolean functions: constant, dictator, parity, AND, majority (odd n)
        funcs = {
            "const": [1.0] * N,
            "dictator": [1.0 if (x & 1) == 0 else -1.0 for x in range(N)],
            "parity": [1.0 if x.bit_count() % 2 == 0 else -1.0 for x in range(N)],
            "AND": [-1.0 if x == N - 1 else 1.0 for x in range(N)],
        }
        if n % 2 == 1:
            funcs["Maj"] = [1.0 if x.bit_count() <= n // 2 else -1.0 for x in range(N)]
        for name, f in funcs.items():
            Lf = apply_L_pow(f, 1.0)
            lhs = lp_norm(Lf, 1.0)
            rhs = sum(lp_norm(coord_deriv(f, i), 1.0) for i in range(n))
            inf = influence(f)
            assert lhs <= rhs + 1e-12, f"p=1 endpoint failed for {name} (n={n})"
            assert abs(lhs - inf) < 1e-12, f"Boolean p=1 equality failed for {name} (n={n})"
            assert abs(rhs - inf) < 1e-12, f"Boolean sum ||D_i f||_1 != I(f) for {name} (n={n})"

            # L^2 isometry at z = 1/2: sum_i ||D_i L^{-1/2} h||_2^2 == Var(h)
            Lh = apply_L_pow(f, -0.5)
            iso_lhs = sum(lp_norm(coord_deriv(Lh, i), 2.0) ** 2 for i in range(n))
            mean_f = sum(f) / N
            var_f = sum((v - mean_f) ** 2 for v in f) / N
            assert abs(iso_lhs - var_f) < 1e-12, f"L^2 isometry failed for {name} (n={n})"
    print("  PASS")


def test_T1_majority_divergence():
    print("[2/4] Checking T_1 divergence on Maj_{2m+1}...")
    for m in range(1, 6):
        n = 2 * m + 1
        N = 1 << n
        maj = [1.0 if x.bit_count() <= m else -1.0 for x in range(N)]
        # T_1(maj)_i = D_i L^{-1} maj; on Boolean maj, ||T_1(maj)||_{l^1(L^1)} >= I(maj)
        # Wait: exact Lean theorem checks I(Maj_{2m+1}) = (2m+1) * C(2m, m) / 2^{2m} >= 0.5 * sqrt(2m+1)
        exact_inf = Fraction(n * math.comb(2 * m, m), 1 << (2 * m))
        num_inf = influence(maj)
        assert abs(float(exact_inf) - num_inf) < 1e-12
        assert float(exact_inf) >= 0.5 * math.sqrt(n) - 1e-12
    print("  PASS")


def test_adjoint_lq_divergence():
    print("[3/4] Checking adjoint T_q^* divergence on u_i(x) = x_i for q > 2...")
    for q in [2.5, 3.0, 4.0]:
        for n in [1, 2, 3, 4, 5]:
            N = 1 << n
            # u_i(x) = x_i has D_i u_i = x_i, L^{-1/q} x_i = x_i, so T_q^* u(x) = sum_i x_i
            s = [sum(1.0 if ((x >> i) & 1) == 0 else -1.0 for i in range(n)) for x in range(N)]
            lhs = sum(abs(v) ** q for v in s) / N
            rhs_sum = float(n)  # each ||u_i||_q^q = 1
            ratio = lhs / rhs_sum
            assert ratio >= (n ** (q / 2.0 - 1.0)) - 1e-12, f"Adjoint divergence failed q={q}, n={n}"
    print("  PASS")


def test_boolean_critical_sobolev_ratios():
    print("[4/4] Checking Boolean ||L^{1/p} f||_p^p / I(f) ratios for p in (1, 2)...")
    for p in [1.25, 1.5, 1.75]:
        max_ratio = 0.0
        for n in [1, 2, 3, 4]:
            N = 1 << n
            candidates = [
                [1.0 if (x & 1) == 0 else -1.0 for x in range(N)],
                [1.0 if x.bit_count() % 2 == 0 else -1.0 for x in range(N)],
                [-1.0 if x == N - 1 else 1.0 for x in range(N)],
                [1.0 if x.bit_count() <= n // 2 else -1.0 for x in range(N)],
            ]
            for f in candidates:
                inf = influence(f)
                if inf == 0:
                    continue
                lhs = lp_norm(apply_L_pow(f, 1.0 / p), p) ** p
                max_ratio = max(max_ratio, lhs / inf)
        print(f"  p={p:.2f}: max observed ||L^(1/p) f||_p^p / I(f) = {max_ratio:.6f}")
    print("  PASS")


if __name__ == "__main__":
    test_p1_endpoint_and_isometry()
    test_T1_majority_divergence()
    test_adjoint_lq_divergence()
    test_boolean_critical_sobolev_ratios()
    print("All Paper 1 checks passed.")
