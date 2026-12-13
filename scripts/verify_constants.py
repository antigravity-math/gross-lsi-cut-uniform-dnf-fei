#!/usr/bin/env python3
"""Deterministic verification of Gross LSI, edge isoperimetry, coordinate-cut bound,
uniform width-w DNF/CNF FEI, and mixed-degree F_2-polynomial FEI
for GrossLSICut.lean and UniformWidthDNFFEI.lean."""

import math
import random


def walsh_transform(vals):
    a = list(vals)
    n = len(a).bit_length() - 1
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


def fourier_entropy_nats(f):
    fhat = walsh_transform(f)
    return -sum((c * c) * math.log(c * c) for c in fhat if c * c > 1e-30)


def total_influence(f):
    fhat = walsh_transform(f)
    return sum(S.bit_count() * (c * c) for S, c in enumerate(fhat))


def test_gross_lsi_and_edge_isoperimetry():
    print("[1/3] Checking Gross LSI Ent(v^2) <= 2*I(v) and edge isoperimetry...")
    rng = random.Random(2026)
    for n in [1, 2, 3, 4]:
        N = 1 << n
        # Test random positive functions for Gross LSI
        for _ in range(10):
            v = [rng.uniform(0.1, 3.0) for _ in range(N)]
            ev2 = sum(x * x for x in v) / N
            ent = sum((x * x) * math.log(x * x) for x in v) / N - ev2 * math.log(ev2)
            # I(v) = sum_i E[(D_i v)^2]
            inf_v = 0.0
            for i in range(n):
                bit = 1 << i
                inf_v += sum((0.5 * (v[x] - v[x ^ bit])) ** 2 for x in range(N)) / N
            assert ent <= 2.0 * inf_v + 1e-11, f"Gross LSI failed at n={n}: {ent} > {2*inf_v}"

        # Edge isoperimetry: 2 * p * ln(1/p) <= (ln 2) * I(f) for Boolean f in {-1,1} with p = Pr[f = -1]
        for k in range(1, N):
            f = [-1.0 if x < k else 1.0 for x in range(N)]
            p = k / N
            inf_f = total_influence(f)
            lhs = 2.0 * p * math.log(1.0 / p)
            rhs = math.log(2.0) * inf_f
            assert lhs <= rhs + 1e-11, f"Edge isoperimetry failed at n={n}, k={k}"
    print("  PASS")


def test_uniform_width_dnf_fei():
    print("[2/3] Checking Uniform Width-w DNF/CNF FEI H(f) <= ((5/2)*ceil(log2(4w)) + 17)*I(f)...")
    for n in [2, 3, 4]:
        N = 1 << n
        # Test width-w DNFs (including single AND_w where I(f) = w * 2^{1-w} -> 0)
        for w in range(1, n + 1):
            # Single term AND_w
            mask = (1 << w) - 1
            f_and = [-1.0 if (x & mask) == mask else 1.0 for x in range(N)]
            # Two-term width-w DNF
            mask2 = ((1 << w) - 1) << max(0, n - w)
            f_dnf = [-1.0 if ((x & mask) == mask or (x & mask2) == mask2) else 1.0 for x in range(N)]
            coeff = 2.5 * math.ceil(math.log2(4 * w)) + 17.0
            for f in [f_and, f_dnf]:
                H = fourier_entropy_nats(f)
                I = total_influence(f)
                assert H <= coeff * I + 1e-12, f"Width-{w} DNF FEI failed: {H} > {coeff * I}"
    print("  PASS")


def test_f2_polynomial_fei():
    print("[3/3] Checking F_2-polynomial FEI (general, quadratic 2*ln(2), cubic 8*ln(2)-3*ln(3))...")
    rng = random.Random(2026)
    n = 4
    N = 1 << n
    quad_const = 2.0 * math.log(2.0)
    cubic_const = 8.0 * math.log(2.0) - 3.0 * math.log(3.0)
    assert cubic_const < 2.25

    for deg in [1, 2, 3]:
        monomials = [S for S in range(1, N) if S.bit_count() <= deg]
        for _ in range(30):
            chosen = [S for S in monomials if rng.random() < 0.35]
            f = []
            for x in range(N):
                parity = 0
                for S in chosen:
                    if (x & S) == S:
                        parity ^= 1
                f.append(-1.0 if parity else 1.0)
            H = fourier_entropy_nats(f)
            I = total_influence(f)
            gen_const = (deg - 1) * math.log(2.0) + 1.0
            assert H <= gen_const * I + 1e-11
            if deg == 2:
                assert H <= quad_const * I + 1e-11
            if deg == 3:
                assert H <= cubic_const * I + 1e-11
    print(f"  Quadratic constant = {quad_const:.6f}, Cubic constant = {cubic_const:.6f} < 2.25")
    print("  PASS")


if __name__ == "__main__":
    test_gross_lsi_and_edge_isoperimetry()
    test_uniform_width_dnf_fei()
    test_f2_polynomial_fei()
    print("All Paper 5 checks passed.")
