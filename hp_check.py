#!/usr/bin/env python3
"""
50-digit mpmath cross-check of the Fourier / Parseval identities for
Ramanujan sums over Z/dZ.
Author: Lluis Eriksson
"""

import json
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50


def mu(n: int) -> int:
    res = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            res = -res
        d += 1
    return -res if n > 1 else res


def phi(n: int) -> int:
    res = n
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            res -= res // d
        d += 1
    if n > 1:
        res -= res // n
    return res


def ram(r: int, c: int) -> int:
    g = math.gcd(r, c)
    q = r // g
    return mu(q) * (phi(r) // phi(q))


def divs(d: int) -> list[int]:
    return [k for k in range(1, d + 1) if d % k == 0]


def main() -> None:
    max_fourier_err = mp.mpf("0")
    max_parseval_err = mp.mpf("0")
    cases = [
        (6, [3]),
        (12, [4, 12]),
        (18, [3, 9]),
        (24, [8, 24]),
        (30, [3, 5, 15]),
        (30, [3, 5, 30]),
        (36, [4, 12, 36]),
        (42, [3, 7, 21]),
        (60, [4, 12, 20, 60]),
        (60, [5, 6, 12]),
    ]
    for d, Y in cases:
        U = [i for i in range(d) if (d // math.gcd(i, d)) in Y]
        # Verify S_Y(j) = sum_{i in U} zeta_d^{i*j} to 50 digits
        s_vals = []
        for j in range(d):
            val = mp.fsum(mp.exp(2 * mp.pi * 1j * i * j / d) for i in U)
            exact = sum(ram(r, math.gcd(d, j)) for r in Y)
            err = abs(val - exact)
            if err > max_fourier_err:
                max_fourier_err = err
            s_vals.append(val)
        # Verify Parseval: sum_{j=1}^{d-1} |S_Y(j)|^2 = |U| * (d - |U|)
        lhs = mp.fsum(abs(v) ** 2 for v in s_vals[1:])
        rhs = mp.mpf(len(U) * (d - len(U)))
        perr = abs(lhs - rhs)
        if perr > max_parseval_err:
            max_parseval_err = perr

    assert max_fourier_err < mp.mpf("1e-45"), f"Fourier err too large: {max_fourier_err}"
    assert max_parseval_err < mp.mpf("1e-45"), f"Parseval err too large: {max_parseval_err}"
    out = {
        "dps": 50,
        "cases_checked": len(cases),
        "max_fourier_err": mp.nstr(max_fourier_err, 6),
        "max_parseval_err": mp.nstr(max_parseval_err, 6),
    }
    Path("results").mkdir(exist_ok=True)
    Path("results/hp_summary.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
