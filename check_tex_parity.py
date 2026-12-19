#!/usr/bin/env python3
"""Verify exact parity between paper/main.tex and generated results/*.{json,txt}."""

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent
TEX = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
VS = json.loads((ROOT / "results" / "verify_summary.json").read_text(encoding="utf-8"))
HP = json.loads((ROOT / "results" / "hp_summary.json").read_text(encoding="utf-8"))
AX_LINES = [
    ln.strip()
    for ln in (ROOT / "results" / "lean_axioms.txt").read_text(encoding="utf-8").splitlines()
    if ln.strip()
]


def fmt_int_tex(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def check_author_and_dashes() -> None:
    assert TEX.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"
    assert "Lluis Eriksson" in TEX, "Missing author 'Lluis Eriksson'"
    assert "Llu\u00eds" not in TEX, "Found accented 'Lluis' in main.tex"
    assert "\u2014" not in TEX, "Found em-dash in main.tex"
    assert "\u2013" not in TEX, "Found en-dash in main.tex"
    bad_dd = [
        (i + 1, ln)
        for i, ln in enumerate(TEX.splitlines())
        if "--" in ln and "leanchecker --fresh" not in ln
    ]
    assert not bad_dd, f"Unexpected '--' in main.tex: {bad_dd[:5]}"


def check_table_extra() -> None:
    m = re.search(r"\\label\{tab:extra\}.*?\\midrule(.*?)\\bottomrule", TEX, re.S)
    assert m, "Could not locate Table tab:extra in main.tex"
    rows = {}
    for ln in m.group(1).splitlines():
        ln = ln.strip()
        if not ln or not ln.endswith(r"\\"):
            continue
        cells = [c.strip() for c in ln[:-2].split("&")]
        assert len(cells) == 6, f"Expected 6 columns in tab:extra row, got {cells}"
        d = int(cells[0])
        rows[d] = cells

    expected = {c["d"]: c for c in VS["extra_exhaustive"]["cases"]}
    assert set(rows.keys()) == set(expected.keys()), (
        f"tab:extra degrees mismatch: tex={sorted(rows.keys())}, json={sorted(expected.keys())}"
    )
    for d, c in expected.items():
        cells = rows[d]
        assert int(cells[1]) == c["num_divisors"], f"d={d} num_divisors mismatch"
        assert int(cells[2]) == c["nonempty_subsets"], f"d={d} nonempty_subsets mismatch"
        assert int(cells[3]) == c["exact_cop"], f"d={d} exact_cop mismatch"
        assert int(cells[4]) == c["both_ext_cop"], f"d={d} both_ext_cop mismatch"
        if c["mod_half_nonconst_checked"]:
            assert int(cells[5]) == c["mod_half_nonconst"], f"d={d} mod_half_nonconst mismatch"
        else:
            assert cells[5] == "n/t", f"d={d} expected 'n/t', got {cells[5]!r}"


def check_section7_counts() -> None:
    assert VS["ast_zero_float"] == [0, 0, 0], f"AST zero-float failed: {VS['ast_zero_float']}"
    d1 = ", ".join(str(c["d"]) for c in VS["theorem1_mod_half"]["cases"])
    d2 = ", ".join(str(c["d"]) for c in VS["theorem2_two_prime"]["cases"])
    d3 = ", ".join(str(c["d"]) for c in VS["theorem3_three_prime"]["cases"])
    checks = [
        f"all ${VS['orthogonality']['even_d_checked']}$ even integers $d \\le {VS['orthogonality']['max_d']}$",
        f"across ${len(VS['theorem1_mod_half']['cases'])}$ degrees (${fmt_int_tex(VS['theorem1_mod_half']['total_subsets'])}$ subsets, $0$ mismatches; $d \\in \\{{$" + d1 + r"$\}$)",
        f"exact Parseval identities on ${VS['theorem1_parseval_exact']['extremal_families_verified']}$ extremal families",
        f"across ${len(VS['theorem2_two_prime']['cases'])}$ degrees (${fmt_int_tex(VS['theorem2_two_prime']['total_nonempty_subsets'])}$ nonempty subsets, $0$ failures; $d \\in \\{{$" + d2 + r"$\}$)",
        f"across ${len(VS['theorem3_three_prime']['cases'])}$ degrees (${fmt_int_tex(VS['theorem3_three_prime']['total_nonempty_subsets'])}$ nonempty subsets, $0$ failures; $d \\in \\{{$" + d3 + r"$\}$)",
        f"${VS['theorem3_symbolic']['case2_tuples_checked']}$ symbolic Case~2 parameter tuples",
        f"across ${fmt_int_tex(VS['theorems4_5']['thm4_subsets_checked'])}$ and ${VS['theorems4_5']['thm5_odd_subsets_checked']}$ subsets",
        f"${HP['dps']}$-digit \\texttt{{mpmath}}",
        f"across ${HP['cases_checked']}$ representative pairs",
    ]
    for s in checks:
        assert s in TEX, f"Missing expected parity string in main.tex: {s!r}"

    for key, label in [("max_fourier_err", "Fourier"), ("max_parseval_err", "Parseval")]:
        mant, exp = HP[key].split("e")
        exp_i = int(exp)
        pat = f"{mant} \\times 10^{{{exp_i}}}"
        assert pat in TEX, f"Missing {label} error {pat!r} in main.tex"


def check_lean_axioms_parity() -> None:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    groups = {"zero": [], "pq": [], "std": []}
    for ln in AX_LINES:
        assert "sorryAx" not in ln and "ofReduceBool" not in ln and "trustCompiler" not in ln
        m0 = re.match(r"^'WildonCoprime\.([^']+)' does not depend on any axioms$", ln)
        m1 = re.match(r"^'WildonCoprime\.([^']+)' depends on axioms: \[([^\]]+)\]$", ln)
        if m0:
            groups["zero"].append(m0.group(1))
        elif m1:
            name = m1.group(1)
            ax = {x.strip() for x in m1.group(2).split(",") if x.strip()}
            assert ax <= allowed, f"Forbidden axiom in {ln}"
            if ax == {"propext", "Quot.sound"}:
                groups["pq"].append(name)
            elif ax == allowed:
                groups["std"].append(name)
            else:
                raise AssertionError(f"Unexpected axiom subset {ax} for {name}")
        else:
            raise AssertionError(f"Unparseable axiom line: {ln}")

    total = len(groups["zero"]) + len(groups["pq"]) + len(groups["std"])
    assert total == 40, f"Expected 40 Lean declarations, got {total}"
    assert f"${len(groups['zero'])} + {len(groups['pq'])} + {len(groups['std'])} = {total}$" in TEX

    sec_m = re.search(r"\\subsection\{Verbatim list of all.*?\\begin\{itemize\}.*?\\end\{itemize\}", TEX, re.S)
    assert sec_m, "Could not locate Lean declaration list in Appendix A"
    block = sec_m.group(0)
    tex_names = [s.replace(r"\_", "_") for s in re.findall(r"\\texttt\{([^}]+)\}", block)]
    # Exclude results/lean_axioms.txt from the subsection header
    tex_decls = [n for n in tex_names if "/" not in n and n != "WildonCoprime"]
    all_lean = groups["zero"] + groups["pq"] + groups["std"]
    assert set(tex_decls) == set(all_lean) and len(tex_decls) == len(all_lean), (
        f"Lean list mismatch: only_tex={set(tex_decls)-set(all_lean)}, only_lean={set(all_lean)-set(tex_decls)}"
    )


def main() -> int:
    check_author_and_dashes()
    check_table_extra()
    check_section7_counts()
    check_lean_axioms_parity()
    print(f"TEX_PARITY_OK: tab:extra=5 rows, lean_decls={len(AX_LINES)}, ast={VS['ast_zero_float']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
