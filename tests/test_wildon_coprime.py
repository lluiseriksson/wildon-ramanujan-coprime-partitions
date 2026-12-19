import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import json
import math
from pathlib import Path
import verify_zero_float as v


def test_ast_zero_float():
    assert v.check_ast_zero_float(Path("verify_zero_float.py")) == (0, 0, 0)


def test_prime_power_ram_mod2():
    for e in range(0, 7):
        for f in range(0, 7):
            assert v.ram_prime_power(2, e, f) % 2 == (1 if e <= 1 else 0)
    for p in (3, 5, 7, 11, 13):
        for e in range(1, 5):
            for f in range(0, 5):
                assert v.ram_prime_power(p, e, f) % 2 == (1 if f + 1 == e else 0)


def test_odd_ram_strict_lower_bound():
    for p in (3, 5, 7, 11, 13, 17):
        for e in range(1, 5):
            pe = (p - 1) * (p ** (e - 1))
            for f in range(0, 5):
                r = v.ram_prime_power(p, e, f)
                assert 2 * r >= -pe
                assert r > -pe
                assert r <= pe


def test_theorem1_extremal_and_mod_half():
    res = v.check_theorem1_mod_half([2, 4, 6, 8, 10, 12, 18, 20, 24, 30, 36, 42])
    for row in res["cases"]:
        assert row["constant_mod_half_count"] in (1, 2)
    ex = v.check_theorem1_parseval_exact([2, 4, 6, 8, 12, 18, 24, 30, 36, 42, 60, 72, 90, 120, 210])
    assert ex["extremal_families_verified"] == 14


def test_theorem2_two_prime():
    res = v.check_theorem2_two_prime([2, 4, 8, 6, 10, 12, 18, 20, 24, 36, 40, 48, 50, 54, 72])
    for row in res["cases"]:
        assert row["mod2_nonzero_cop"] == 0
        assert row["exact_cop"] == 0


def test_theorem3_three_prime_and_modq():
    res = v.check_theorem3_three_prime([30, 42, 60, 70, 84, 140])
    for row in res["cases"]:
        assert row["exact_cop"] == 0
        assert row["modq_nonconst"] in (0, None)


def test_theorem3_symbolic_twin_primes():
    sym = v.check_theorem3_symbolic_twin_and_all_a()
    assert sym["case2_tuples_checked"] > 0


def test_theorems_4_5():
    res = v.check_theorems_4_and_5([12, 20, 24, 36, 40, 48, 60, 72], [6, 10, 12, 18, 24, 30, 36, 42, 60])
    assert res["thm4_subsets_checked"] > 0
    assert res["thm5_odd_subsets_checked"] > 0


def test_orthogonality_and_results():
    assert v.check_tensor_and_orthogonality(120)["even_d_checked"] == 60
    summary = json.loads(Path("results/verify_summary.json").read_text(encoding="utf-8"))
    assert summary["ast_zero_float"] == [0, 0, 0]
