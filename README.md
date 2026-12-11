# Drury–Arveson Multiplier Radius of the Unit Ball: Formal & Exact-ℚ Verification

Dual-layer machine-checked verification companion for:

> **The Drury–Arveson Multiplier Radius of the Unit Ball ($\lim_{d\to\infty} DA_d / \sqrt{(\ln d)/d} = 1$), Sharp Homogeneous Row-Contraction Constants via Szegő–Kobayashi Gradients, Exact Platonic Extremizers, and $p$-Powered Complete-Pick Bohr Sets**

## Contents

- `DruryArvesonMultiplierRadius.lean` — Standalone pure-`Init` Lean 4.36.0 formalization (**28 theorems**, `0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`) covering:
  - Binomial absorption and gradient–ball identity (`gradient_ball_binom_identity`, `gradient_ball_n1`, `gradient_ball_n2`)
  - Exact sum-of-squares (SOS) identities and nonnegativity for the $W$-state ($n=3$, $R(2,3) \ge 3/2$), tetrahedral ($n=4$, $R(2,4) \ge \sqrt{3}$), and octahedral ($n=6$, $R(2,6) \ge 3/\sqrt{2}$) homogeneous extremizers on $\mathbb{B}_2$
  - Radial–tangential and enhanced Schwarz–Pick–Parseval weight identities and strict dominance (`radial_tangential_weight_identity`, `enhanced_rt_weight_strictly_dominates`, `enhanced_rt_n1_identity`)
  - Certified rational brackets on $DA_2$ (`da2_parseval_certified`, `da2_upper_certified`)
  - Exact $p$-powered Complete-Pick Bohr threshold identities, SOS verification, Wiener/Water-Filling breakdown witness at $p = 3$, and universal $1/\sqrt{2}$ obstruction witness (`complete_pick_p_threshold_identity`, `bohr_p1_nonneg`, `bohr_p32_sos_identity`, `bohr_p3_phase_transition_witness`, `da_sqrt2_obstruction_witness`)
  - Gaussian covering-net exponent identity (`gaussian_net_exponent_check`)
- `AuditAxioms.lean` — Automated `#print axioms` audit checking all 28 exported theorems against forbidden axioms.
- `verify_m18_zero_float.py` — AST-audited zero-float exact-$\mathbb{Q}$ (`fractions.Fraction`) verifier certifying all Platonic SOS identities, $DA_2 \in (0.564, 0.841)$, rigorous geometric-tail Enhanced Radial–Tangential Schwarz–Pick–Parseval lower bounds across all 10 finite dimensions $d \in \{2, 3, 4, 5, 6, 8, 10, 20, 50, 100\}$, and $p$-powered Complete-Pick Bohr thresholds across 20 rational values of $p \in (0, 2]$ plus the $p = 3$ breakdown witness.
- `test_m18_cert.py` — `pytest` suite including an AST zero-float guard verifying that `verify_m18_zero_float.py` contains zero floating-point literals, calls, or imports.
- `make_m18_figures.py` — Reproducible STIX figure generation script for Figures 1–2 of the manuscript.

## Quick Verification

```bash
# 1. Zero-float exact-Q verification + AST audit
python verify_m18_zero_float.py
pytest -v test_m18_cert.py

# 2. Lean 4.36.0 standalone pure-Init compilation & axiom audit
lean -o DruryArvesonMultiplierRadius.olean DruryArvesonMultiplierRadius.lean
LEAN_PATH=. lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
