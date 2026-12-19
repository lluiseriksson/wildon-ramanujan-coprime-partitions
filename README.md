# Coprime Partitions of Ramanujan Sums

**Exact modulo-$d/2$ rigidity and unconditional resolution of Wildon's conjecture for $d = 2^a p^b$ and $d = 2^a pq$**

Author: Lluis Eriksson
License: MIT

## Overview

This repository accompanies the paper *Coprime Partitions of Ramanujan Sums: Exact Modulo-$d/2$ Rigidity and Unconditional Resolution of Wildon's Conjecture for $2^a p^b$ and $2^a pq$* (`paper/main.tex`, `paper/main.pdf`).

For an even integer $d = 2^a m$ ($a \ge 1$, $m$ odd), Wildon (`arXiv:1705.07502v2`, Conjecture 6.3, label `conj:coprime`; published in *Math. Proc. Cambridge Philos. Soc.* 168(3), 2020, 613-633) conjectured that a subset $X \subseteq D$ containing $2$ yields a coprime partition $\mathcal{P}_X$ of $D \setminus \{d\}$ via $c \mapsto \sum_{r \in X} R_{rc}$ if and only if $X = D \setminus \{1\}$ or $X = D$.

This paper establishes five unconditional analytical results (and explicitly notes that the general conjecture remains open for arbitrary even $d$):

1. **Exact modulo-$d/2$ classification (Theorem 1.1):** Complete Parseval/Fourier classification of all $Y = D \setminus (X \cup \{1\}) \subseteq D \setminus \{1,2\}$ for which $S_Y(c) \pmod{d/2}$ is constant on $D \setminus \{d\}$.
2. **All $d = 2^a p^b$ (Theorem 1.2):** Complete unconditional resolution for all $a \ge 1$, $b \ge 0$, and odd prime $p$, generalizing Wildon's Proposition 6.5 (`2^n`, `2^n p`, `2p^n`).
3. **All $d = 2^a pq$ (Theorem 1.3):** Complete unconditional resolution for all $a \ge 1$ and distinct odd primes $p, q$, plus modulo-$q$ rigidity for $d = 2pq$ ($p < q$).
4. **Universal elimination laws (Theorem 1.4):** No nonempty $Y$ that is purely odd, purely divisible by $4$, or (when $a \ge 2$) contains an even divisor with $\max_{r \in Y} v_2(r) < a$ yields a coprime partition.
5. **Burnside $B$-group corollary (Corollary 1.5):** Combines Theorems 1.2 and 1.3 with Wildon's reduction (Section 6.5, arXiv v2) for composite even $d = 2^a p^b$ and all $d = 2^a pq$.

## Verification Layers

All computational checks are supplementary to the analytical proofs in Sections 3 through 6:

- `verify_zero_float.py`: Pure-Python exact integer/rational checker (AST zero-float tuple `(0, 0, 0)`), outputs `results/verify_summary.json`.
- `hp_check.py`: 50-digit `mpmath` Fourier/Parseval cross-check across 10 pairs, outputs `results/hp_summary.json`.
- `tests/test_wildon_coprime.py`: `pytest -W error` test suite (9 tests).
- `check_tex_parity.py`: Verifies exact parity between `paper/main.tex` (Table 1, Section 7 counts, Appendix A Lean declaration inventory) and `results/`.
- `lean/WildonCoprime.lean` & `lean/AuditAxioms.lean`: Pure-`Init` Lean 4.36.0 formalization of 40 declarations (0 `sorry`, 0 `native_decide`, `-DwarningAsError=true`, checked by `leanchecker --fresh`, axioms subset of `{propext, Classical.choice, Quot.sound}`). Does not formalize the full complex Fourier transform or the permutation-group reduction.
- `SHA256SUMS`: LF checksums covering tracked source, data, and PDF artifacts.

## Reproducing Checks

```bash
python3 verify_zero_float.py
python3 hp_check.py
python3 check_tex_parity.py
pytest -W error -v
sha256sum -c SHA256SUMS

cd lean
lake build WildonCoprime
lake env lean AuditAxioms.lean
lake env leanchecker --fresh WildonCoprime
```
