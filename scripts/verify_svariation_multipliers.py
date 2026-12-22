"""Numerical checks for the paper on Fourier multipliers of bounded s-variation.

Usage: python3 scripts/verify_svariation_multipliers.py
Writes scripts/svariation_multipliers_verification.json; the exit code is 1 if a check fails.
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
checks = {}


def record(name, ok, **data):
    checks[name] = {"passed": bool(ok), **data}


def rudin_shapiro(n):
    a, b = np.ones(1), np.ones(1)
    for _ in range(n):
        a, b = np.concatenate([a, b]), np.concatenate([a, -b])
    return a, b


def poly(c, t):
    return np.exp(2j * np.pi * np.outer(t, np.arange(len(c)))) @ c


# 1. Rudin-Shapiro identity and lower bound for Dirichlet sums
t = rng.random(400)
err = 0.0
for n in range(9):
    a, b = rudin_shapiro(n)
    err = max(err, np.max(np.abs(np.abs(poly(a, t)) ** 2 + np.abs(poly(b, t)) ** 2 - 2 * 2 ** n)) / 2 ** n)
record("rudin_shapiro_identity", err < 1e-9, max_relative_error=float(f"{err:.1e}"))
low = min(np.min(np.abs(poly(np.ones(L), np.linspace(-1, 1, 201) / (8 * L)))) / L for L in (1, 2, 4, 16, 64, 256))
record("dirichlet_lower_bound", low >= 0.5, min_ratio_to_L=round(float(low), 4))

# 2. Pointwise gain of the test functions, against the bounds of the paper
rows, ok = [], True
for q in (2.5, 3.0, 4.0, 8.0):
    for n in range(1, 8):
        L = 2 ** n
        a, _ = rudin_shapiro(n)
        x = rng.random(40)
        shifts = np.arange(4 * L) / (4 * L)
        inp = np.array([np.sum(np.abs(poly(a, s - shifts)) ** q) ** (1 / q) for s in x])
        out = np.array([np.sum(np.abs(poly(np.ones(L), s - shifts)) ** q) ** (1 / q) for s in x])
        lower = (L ** (q / 2 - 1) / (4 * 2 ** (q / 2) * 2 ** q)) ** (1 / q)
        ratio = float(np.min(out / inp))
        ok &= ratio >= lower
        if n == 7:
            rows.append({"q": q, "L": L, "ratio": round(ratio, 4),
                         "ratio_over_power": round(ratio / L ** (0.5 - 1 / q), 4)})
record("pointwise_gain", ok, last_generation=rows)

# 3. Sign blocks for N = 1,..,6: moments, operator norm, R-bound against Khintchine's constant (q = 4)
ok, worst = True, 0.0
q = 4.0
for N in range(1, 7):
    signs = np.array(list(itertools.product([1.0, -1.0], repeat=N)))
    c = (2.0 ** N * N ** (q / 2 - 1)) ** (-1 / q)
    for _ in range(60):
        z = np.exp(2j * np.pi * rng.random(N))
        out = c * np.sum(np.abs(signs @ z) ** q) ** (1 / q)
        ok &= out >= N ** (1 / q) - 1e-9
        m = int(rng.integers(1, 7))
        k = rng.integers(0, N, m)
        X = rng.normal(size=(m, N)) * (rng.random((m, N)) < 0.6)
        eta = np.array(list(itertools.product([1.0, -1.0], repeat=m)))
        den = np.mean(np.sum(np.abs(eta @ X) ** q, axis=1) ** (2 / q)) ** 0.5
        coeff = np.zeros((m, N))
        coeff[np.arange(m), k] = X[np.arange(m), k]
        num = np.mean(np.sum(np.abs(c * (eta @ coeff) @ signs.T) ** q, axis=1) ** (2 / q)) ** 0.5
        if den > 0:
            worst = max(worst, num / den)
record("sign_block_lower_bound", ok)
record("r_bound_q4", worst <= 3 ** 0.25 + 1e-9, largest_ratio=round(float(worst), 4), bound=round(3 ** 0.25, 4))

# 4. Summability of the dyadic variations: rho > r converges, rho = r does not (q = 4, r = 4)
def partial(rho, n):
    return sum(2.0 ** (k * k + rho * (k + 1) - rho * k * k / 4) for k in range(n))


conv = abs(partial(4.4, 60) / partial(4.4, 55) - 1)
grow = partial(4.0, 20) / partial(4.0, 15)
record("summability_threshold", conv < 1e-9 and grow > 1e5, relative_change_rho_4_4=float(f"{conv:.1e}"),
       growth_rho_4=float(f"{grow:.3e}"))

# 5. Rank-one diagonal blocks l^q -> l^t: bounded on L^2 (remark in the paper), here t = 4/3, q = 4
worst = 0.0
tt, qq = 4 / 3, 4.0
for n in (2, 3, 4):
    L = 2 ** n
    a, _ = rudin_shapiro(n)
    for N in (L, 4 * L):
        F = rng.normal(size=(N, L)) + 1j * rng.normal(size=(N, L))
        F[: N // 2] = a * np.exp(-2j * np.pi * np.outer(np.arange(N // 2) / (N // 2), np.arange(L)))
        G = F * a
        T = 8 * L
        f, g = np.fft.fft(F, T, axis=1), np.fft.fft(G, T, axis=1)
        nf = np.mean(np.sum(np.abs(f) ** qq, axis=0) ** (2 / qq)) ** 0.5
        ng = N ** (-(1 / tt - 1 / qq)) * np.mean(np.sum(np.abs(g) ** tt, axis=0) ** (2 / tt)) ** 0.5
        worst = max(worst, ng / nf)
record("diagonal_blocks_bounded_on_L2", worst <= 1 + 1e-12, largest_ratio=round(float(worst), 4))

out = {"all_passed": all(c["passed"] for c in checks.values()), "checks": checks}
Path(__file__).with_name("svariation_multipliers_verification.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out, indent=1))
sys.exit(0 if out["all_passed"] else 1)
