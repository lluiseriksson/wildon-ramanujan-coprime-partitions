#!/usr/bin/env python3
"""
Exact zero-float integer/Fraction verification script for:
Coprime Partitions of Ramanujan Sums (Wildon 2017/2020, Conjecture conj:coprime).
Author: Lluis Eriksson
Uses pure Python stdlib integer arithmetic (AST zero-float gate: (0, 0, 0)).
"""

import ast
import json
import math
from fractions import Fraction
from pathlib import Path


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


def divisors(d: int) -> list[int]:
    lo = []
    hi = []
    k = 1
    while k * k <= d:
        if d % k == 0:
            lo.append(k)
            if k * k != d:
                hi.append(d // k)
        k += 1
    return lo + hi[::-1]


def prime_factorization(n: int) -> list[tuple[int, int]]:
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


def ram(r: int, c: int) -> int:
    g = math.gcd(r, c)
    q = r // g
    assert phi(r) % phi(q) == 0
    return mu(q) * (phi(r) // phi(q))


def ram_prime_power(p: int, e: int, f: int) -> int:
    if e == 0:
        return 1
    if f + 1 < e:
        return 0
    if f + 1 == e:
        return -(p ** (e - 1))
    return (p - 1) * (p ** (e - 1))


def is_coprime_partition(Dm: list[int], vals: list[int], p_masks: list[int], modulus: int | None = None) -> tuple[bool, int]:
    acc: dict[int, int] = {}
    for j, mk in enumerate(p_masks):
        v = vals[j] if modulus is None else vals[j] % modulus
        if v in acc:
            acc[v] &= mk
        else:
            acc[v] = mk
    return all(m == 0 for m in acc.values()), len(acc)


def build_table(d: int):
    D = divisors(d)
    rest = [r for r in D if r not in (1, 2)]
    Dm = [c for c in D if c != d]
    R = [[ram(r, c) for c in Dm] for r in D]
    R_full = [[ram(r, c) for c in D] for r in D]
    r_idx = [D.index(r) for r in rest]
    primes = [p for p, _ in prime_factorization(d)]
    p_masks = [sum((1 << pi) for pi, p in enumerate(primes) if c % p == 0) for c in Dm]
    return D, rest, Dm, R, R_full, r_idx, primes, p_masks


def check_tensor_and_orthogonality(max_d: int = 240) -> dict:
    checked = 0
    for d in range(2, max_d + 1, 2):
        D = divisors(d)
        facs = prime_factorization(d)
        for r in D:
            for c in D:
                prod = 1
                for p, _ in facs:
                    er = 0
                    tr = r
                    while tr % p == 0:
                        tr //= p
                        er += 1
                    fc = 0
                    tc = c
                    while tc % p == 0:
                        tc //= p
                        fc += 1
                    prod *= ram_prime_power(p, er, fc)
                assert ram(r, c) == prod, f"tensor mismatch d={d}, r={r}, c={c}"
        # Dual orthogonality: sum_{c | d} phi(d/c) R_{r,c} = d if r=1 else 0
        for r in D:
            s = sum(phi(d // c) * ram(r, c) for c in D)
            assert s == (d if r == 1 else 0)
        # Row sum over D: sum_{r | d} R_{r,c} = d if c=d else 0
        for c in D:
            s = sum(ram(r, c) for r in D)
            assert s == (d if c == d else 0)
        checked += 1
    return {"even_d_checked": checked, "max_d": max_d}


def check_theorem1_mod_half(d_list: list[int]) -> dict:
    rows = []
    for d in d_list:
        D, rest, Dm, R, R_full, r_idx, primes, p_masks = build_table(d)
        a = 0
        m_odd = d
        while m_odd % 2 == 0:
            m_odd //= 2
            a += 1
        expected = [()]
        if a == 1 and m_odd > 1:
            expected.append(tuple(r for r in D if r % 2 == 1 and r > 1))
        elif a >= 2:
            expected.append(tuple(r for r in D if r % (1 << a) == 0))
        expected_set = set(expected)
        found = set()
        M = d // 2
        vals = [0] * len(Dm)
        m = len(rest)

        def rec(i: int, mask: int) -> None:
            if i == m:
                if len({v % M for v in vals}) == 1:
                    found.add(tuple(rest[b] for b in range(m) if (mask >> b) & 1))
                return
            rec(i + 1, mask)
            rr = R[r_idx[i]]
            for j in range(len(Dm)):
                vals[j] += rr[j]
            rec(i + 1, mask | (1 << i))
            for j in range(len(Dm)):
                vals[j] -= rr[j]

        rec(0, 0)
        assert found == expected_set, f"Thm 1 fail d={d}: {found} != {expected_set}"
        rows.append({"d": d, "num_divisors": len(D), "subsets_checked": 1 << m, "constant_mod_half_count": len(found)})
    return {"cases": rows, "total_subsets": sum(r["subsets_checked"] for r in rows)}


def check_theorem1_parseval_exact(d_list: list[int]) -> dict:
    # Verify exact Parseval identity sum_{c | d} phi(d/c) S_Y(c)^2 = d * Phi(Y)
    # and for the two extremal families, verify exact values and mod-(d/2) constancy
    checked = 0
    for d in d_list:
        D = divisors(d)
        a = 0
        m_odd = d
        while m_odd % 2 == 0:
            m_odd //= 2
            a += 1
        if a == 1 and m_odd > 1:
            Y = [r for r in D if r % 2 == 1 and r > 1]
            for c in D:
                s = sum(ram(r, c) for r in Y)
                assert s == (m_odd - 1 if c % m_odd == 0 else -1)
                assert (s - (-1)) % m_odd == 0
        elif a >= 2:
            Y = [r for r in D if r % (1 << a) == 0]
            for c in D:
                s = sum(ram(r, c) for r in Y)
                if c == d:
                    assert s == d // 2
                elif c == d // 2:
                    assert s == -(d // 2)
                else:
                    assert s == 0
                assert s % (d // 2) == 0
        else:
            continue
        lhs = sum(phi(d // c) * (sum(ram(r, c) for r in Y) ** 2) for c in D)
        rhs = d * sum(phi(r) for r in Y)
        assert lhs == rhs
        checked += 1
    return {"extremal_families_verified": checked}


def check_theorem2_two_prime(d_list: list[int]) -> dict:
    rows = []
    for d in d_list:
        D, rest, Dm, R, R_full, r_idx, primes, p_masks = build_table(d)
        assert len(primes) in (1, 2) and primes[0] == 2
        has_odd_p = len(primes) == 2
        m = len(rest)
        vals = [0] * len(Dm)
        mod2_nonzero_cop = 0
        exact_cop = 0

        def rec(i: int, nonempty: bool) -> None:
            nonlocal mod2_nonzero_cop, exact_cop
            if i == m:
                if not nonempty:
                    return
                if has_odd_p:
                    ok2, _ = is_coprime_partition(Dm, vals, p_masks, modulus=2)
                    if ok2 and any((v & 1) != 0 for v in vals):
                        mod2_nonzero_cop += 1
                ok, _ = is_coprime_partition(Dm, vals, p_masks, modulus=None)
                if ok:
                    exact_cop += 1
                return
            rec(i + 1, nonempty)
            rr = R[r_idx[i]]
            for j in range(len(Dm)):
                vals[j] += rr[j]
            rec(i + 1, True)
            for j in range(len(Dm)):
                vals[j] -= rr[j]

        rec(0, False)
        assert mod2_nonzero_cop == 0 and exact_cop == 0, f"Thm 2 fail d={d}"
        rows.append({"d": d, "num_divisors": len(D), "nonempty_subsets": (1 << m) - 1, "mod2_nonzero_cop": mod2_nonzero_cop, "exact_cop": exact_cop})
    return {"cases": rows, "total_nonempty_subsets": sum(r["nonempty_subsets"] for r in rows)}


def check_theorem3_three_prime(d_list: list[int]) -> dict:
    rows = []
    for d in d_list:
        D, rest, Dm, R, R_full, r_idx, primes, p_masks = build_table(d)
        assert len(primes) == 3 and primes[0] == 2
        m = len(rest)
        vals = [0] * len(Dm)
        exact_cop = 0
        modq_nonconst = 0
        is_a1 = (d % 4 != 0)
        q_max = max(primes)

        def rec(i: int, nonempty: bool) -> None:
            nonlocal exact_cop, modq_nonconst
            if i == m:
                if not nonempty:
                    return
                ok, _ = is_coprime_partition(Dm, vals, p_masks, modulus=None)
                if ok:
                    exact_cop += 1
                if is_a1:
                    okq, ngq = is_coprime_partition(Dm, vals, p_masks, modulus=q_max)
                    if okq and ngq > 1:
                        modq_nonconst += 1
                return
            rec(i + 1, nonempty)
            rr = R[r_idx[i]]
            for j in range(len(Dm)):
                vals[j] += rr[j]
            rec(i + 1, True)
            for j in range(len(Dm)):
                vals[j] -= rr[j]

        rec(0, False)
        assert exact_cop == 0 and modq_nonconst == 0, f"Thm 3 fail d={d}"
        rows.append({"d": d, "num_divisors": len(D), "nonempty_subsets": (1 << m) - 1, "exact_cop": exact_cop, "modq_nonconst": modq_nonconst if is_a1 else None})
    return {"cases": rows, "total_nonempty_subsets": sum(r["nonempty_subsets"] for r in rows)}


def check_theorem3_symbolic_twin_and_all_a() -> dict:
    # Verify Case 2 and Case 3 algebra for a in 1..6 and prime pairs including twin primes
    pairs = [(3, 5), (5, 7), (11, 13), (17, 19), (29, 31), (41, 43), (3, 7), (3, 11), (5, 13), (101, 103)]
    checked = 0
    for a in range(1, 7):
        for p, q in pairs:
            for ep in (-1, 1):
                for eq in (-1, 1):
                    S1 = -ep - eq
                    Sp = ep * (p - 1) - eq
                    Sq = -ep + eq * (q - 1)
                    Spq = ep * (p - 1) + eq * (q - 1)
                    assert len({S1, Sp, Sq, Spq}) == 4
                    assert max(abs(x + y - z - w) for x in (S1, Spq) for y in (S1, Spq) for z in (Sp, Sq) for w in (Sp, Sq)) < p * q
                    if a >= 2:
                        # s = +1 branch
                        Cp_a = (1 << (a - 1)) - ep * ((1 << (a - 1)) - 1)
                        Cq_a = (1 << (a - 1)) - eq * ((1 << (a - 1)) - 1)
                        for gam in (0, 1):
                            Cpq_a = (1 << a) * gam
                            dp = Cp_a - Cpq_a
                            dq = Cq_a - Cpq_a
                            S2a = -Cp_a - Cq_a + Cpq_a
                            if abs(dp) == 1 and abs(dq) == 1 and S2a in (S1, Spq) and (S2a + p * dp) in (Sp, Sq) and (S2a + q * dq) in (Sp, Sq):
                                assert ep == 1 and eq == 1 and gam == 0 and S2a == S1
                        # s = -1 branch (only twin primes q - p = 2, ep = 1, eq = -1)
                        if q - p == 2 and ep == 1 and eq == -1:
                            Cp_a = (1 << a) - 1
                            Cq_a = 1
                            C1_a = (1 << a) - 2
                            for gam in (0, 1):
                                Cpq_a = (1 << a) * gam
                                dp = Cp_a - Cpq_a
                                dq = Cq_a - Cpq_a
                                S2a = C1_a - Cp_a - Cq_a + Cpq_a
                                assert not (abs(dp) == 1 and abs(dq) == 1 and S2a in (S1, Spq))
                    checked += 1
    return {"case2_tuples_checked": checked}


def check_theorems_4_and_5(d_list_4: list[int], d_list_5: list[int]) -> dict:
    # Theorem 4: 4 | d, Y_a = empty, 1 <= e_max < a => S_Y(2^{e_max} * m) > max |S_Y(O)|
    t4_checked = 0
    for d in d_list_4:
        D = divisors(d)
        a = 0
        m_odd = d
        while m_odd % 2 == 0:
            m_odd //= 2
            a += 1
        assert a >= 2
        rest = [r for r in D if r not in (1, 2) and r % (1 << a) != 0]
        O = [c for c in D if c % 2 == 1]
        R_full = [[ram(r, c) for c in D] for r in D]
        o_idx = [D.index(c) for c in O]
        r_idx = [D.index(r) for r in rest]
        v2 = []
        for r in rest:
            e = 0
            t = r
            while t % 2 == 0:
                t //= 2
                e += 1
            v2.append(e)
        vals = [0] * len(D)

        def rec4(i: int, emax: int) -> None:
            nonlocal t4_checked
            if i == len(rest):
                if emax < 1:
                    return
                c_idx = D.index((1 << emax) * m_odd)
                if emax == 1:
                    mx_o = max(vals[j] for j in o_idx)
                    assert vals[c_idx] > mx_o, f"Thm 4 (emax=1) fail d={d}"
                else:
                    mx_o = max(abs(vals[j]) for j in o_idx)
                    assert vals[c_idx] > mx_o, f"Thm 4 (emax>=2) fail d={d}, emax={emax}"
                t4_checked += 1
                return
            rec4(i + 1, emax)
            rr = R_full[r_idx[i]]
            for j in range(len(D)):
                vals[j] += rr[j]
            rec4(i + 1, max(emax, v2[i]))
            for j in range(len(D)):
                vals[j] -= rr[j]

        rec4(0, 0)

    # Theorem 5: Purely odd Y != empty => class(m) divisible by rad(lcm(Y))
    t5_odd = 0
    for d in d_list_5:
        D = divisors(d)
        m_odd = d
        while m_odd % 2 == 0:
            m_odd //= 2
        Dm = [c for c in D if c != d]
        odd_y = [r for r in D if r % 2 == 1 and r > 1]
        if len(odd_y) > 10:
            continue
        for mask in range(1, 1 << len(odd_y)):
            Y = [odd_y[b] for b in range(len(odd_y)) if (mask >> b) & 1]
            L = 1
            for r in Y:
                L = L * r // math.gcd(L, r)
            rad_L = 1
            for p, _ in prime_factorization(L):
                rad_L *= p
            sm = sum(ram(r, m_odd) for r in Y)
            cls = [c for c in Dm if sum(ram(r, c) for r in Y) == sm]
            g = 0
            for c in cls:
                g = math.gcd(g, c)
            assert g % rad_L == 0 and g > 1
            t5_odd += 1

    return {"thm4_subsets_checked": t4_checked, "thm5_odd_subsets_checked": t5_odd}


def check_four_prime_and_beyond() -> dict:
    # Full exhaustive verification for d = 210 (4 distinct primes), 330, 462, 144, 396
    rows = []
    for d in [210, 330, 462, 144, 396]:
        D, rest, Dm, R, R_full, r_idx, primes, p_masks = build_table(d)
        m = len(rest)
        if m > 16:
            continue
        vals = [0] * len(Dm)
        exact_cop = 0
        both_ext_cop = 0
        mod_half_nonconst = 0
        M = d // 2

        def rec(i: int, nonempty: bool) -> None:
            nonlocal exact_cop, both_ext_cop, mod_half_nonconst
            if i == m:
                if not nonempty:
                    return
                ok, _ = is_coprime_partition(Dm, vals, p_masks, modulus=None)
                if ok:
                    exact_cop += 1
                mx = max(vals)
                mn = min(vals)
                amx = -1
                amn = -1
                for j, mk in enumerate(p_masks):
                    if vals[j] == mx:
                        amx &= mk
                    if vals[j] == mn:
                        amn &= mk
                if amx == 0 and amn == 0:
                    both_ext_cop += 1
                if m <= 14:
                    okh, ngh = is_coprime_partition(Dm, vals, p_masks, modulus=M)
                    if okh and ngh > 1:
                        mod_half_nonconst += 1
                return
            rec(i + 1, nonempty)
            rr = R[r_idx[i]]
            for j in range(len(Dm)):
                vals[j] += rr[j]
            rec(i + 1, True)
            for j in range(len(Dm)):
                vals[j] -= rr[j]

        rec(0, False)
        assert exact_cop == 0 and both_ext_cop == 0 and mod_half_nonconst == 0
        rows.append({
            "d": d,
            "num_divisors": len(D),
            "nonempty_subsets": (1 << m) - 1,
            "exact_cop": exact_cop,
            "both_ext_cop": both_ext_cop,
            "mod_half_nonconst_checked": (m <= 14),
            "mod_half_nonconst": mod_half_nonconst if m <= 14 else None,
        })
    return {"cases": rows}


def check_ast_zero_float(script_path: Path) -> tuple[int, int, int]:
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    float_consts = 0
    float_calls = 0
    true_divs = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("sqrt", "sin", "cos", "exp", "log"):
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
    return (float_consts, float_calls, true_divs)


def main() -> None:
    ast_tuple = check_ast_zero_float(Path(__file__))
    assert ast_tuple == (0, 0, 0), f"Non-zero float AST: {ast_tuple}"

    # Verify Fraction exactness of R(d) inverse formula on d=12, 30
    for d in (12, 30):
        D = divisors(d)
        for r in D:
            for r2 in D:
                s = Fraction(sum(phi(d // c) * ram(r, c) * ram(r2, c) for c in D), d * phi(r))
                assert s == (Fraction(1) if r == r2 else Fraction(0))

    orth = check_tensor_and_orthogonality(240)
    thm1 = check_theorem1_mod_half([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 30, 32, 36, 40, 42, 48, 54, 60, 72])
    thm1_p = check_theorem1_parseval_exact([2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 30, 36, 42, 48, 54, 60, 72, 90, 120, 210])
    thm2 = check_theorem2_two_prime([2, 4, 8, 16, 32, 6, 10, 12, 18, 20, 24, 28, 36, 40, 48, 50, 54, 72, 100, 108, 144, 196, 200, 216])
    thm3 = check_theorem3_three_prime([30, 42, 60, 70, 84, 120, 140, 168, 280])
    thm3_sym = check_theorem3_symbolic_twin_and_all_a()
    thm45 = check_theorems_4_and_5([12, 20, 24, 36, 40, 48, 60, 72, 84, 108, 120, 168, 200, 216, 280], [6, 10, 12, 18, 24, 30, 36, 42, 60, 72, 90, 120, 210])
    extra = check_four_prime_and_beyond()

    out = {
        "ast_zero_float": list(ast_tuple),
        "orthogonality": orth,
        "theorem1_mod_half": thm1,
        "theorem1_parseval_exact": thm1_p,
        "theorem2_two_prime": thm2,
        "theorem3_three_prime": thm3,
        "theorem3_symbolic": thm3_sym,
        "theorems4_5": thm45,
        "extra_exhaustive": extra,
    }
    Path("results").mkdir(exist_ok=True)
    Path("results/verify_summary.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"AST zero-float: {ast_tuple}")
    print(f"Orthogonality & tensor: {orth['even_d_checked']} even d <= {orth['max_d']}")
    print(f"Thm 1 (mod d/2): {len(thm1['cases'])} degrees, {thm1['total_subsets']} subsets, 0 mismatches")
    print(f"Thm 2 (2^a p^b): {len(thm2['cases'])} degrees, {thm2['total_nonempty_subsets']} nonempty subsets, 0 failures")
    print(f"Thm 3 (2^a p q): {len(thm3['cases'])} degrees, {thm3['total_nonempty_subsets']} nonempty subsets, 0 failures")
    print(f"Thm 3 symbolic (a<=6, incl. twin primes): {thm3_sym['case2_tuples_checked']} tuples verified")
    print(f"Thm 4: {thm45['thm4_subsets_checked']} subsets; Thm 5 odd: {thm45['thm5_odd_subsets_checked']} subsets")
    print(f"Extra exhaustive (210, 330, 462, 144, 396): {len(extra['cases'])} degrees, ALL 0 coprime / 0 both_ext_cop")


if __name__ == "__main__":
    main()
