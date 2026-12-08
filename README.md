# Exact Classical Algebraic Curves, Rational Parametrizations, Evolutes, Pedals, and Envelopes

*Folium–Cissoid–Strophoid–Witch Cubics, Lemniscate–Cardioid–Nephroid–Astroid–Deltoid Quartics and Sextics, and Farouki–Sakkalis Curvature–Envelope Duality*

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Date:** December 8, 2026  
**License:** Code & Lean proofs under `MIT`; Manuscript under `CC-BY-4.0`.

## Overview

A unified division-free polynomial, rational-circle, and algebraic differential-geometry formalization of **26 classical theorems** across plane algebraic curves, evolutes, pedals, catacaustics, and envelopes — machine-checked standalone in **zero-Mathlib Lean 4.36.0** (`-DwarningAsError=true`, `0 sorry`, core axioms `[propext, Classical.choice, Quot.sound]` only) and cross-verified by a strict **AST-audited zero-float & zero-division SymPy/`pytest` suite**:

1. **Rational Cubics, Asymptotes, Inflections, and Abel Group Laws (Theorems 1–6):** Folium of Descartes rational parametrization, one-sided asymptote positivity, and exact Abel collinearity determinant $\det_3 = 9a^2\prod(t_i-t_j)(t_1t_2t_3+1)$ ($t_1t_2t_3=-1$); Cissoid of Diocles as parabola pedal & Delian cube-duplication intersection ($t^3=2$); Right Strophoid rectangular-hyperbola inversion & orthogonal focal chords through $(-a,0)$; Witch of Agnesi inflection height ($3t^2=1, y=3a/2$) & circle-chord law; Tschirnhausen Cubic exact Pythagorean-hodograph arc-length $(x')^2+(y')^2 = (3a(1+t^2))^2$; Maclaurin Trisectrix exact triple-angle tangent slope $(3t-t^3)/(1-3t^2)$.
2. **Classical Quartics — Lemniscates, Cardioid, Limaçon, Conchoid, Steiner Deltoid, and Bifolium (Theorems 7–13):** Lemniscate of Bernoulli rational quartic, bipolar product $d_1^2 d_2^2 = c^4$, and hyperbola inversion; Lemniscate of Gerono orthogonal nodal tangents ($\pm 1$); Cardioid constant cusp-chord length $2a$ and orthogonal endpoint tangents; Limaçon of Pascal circle pedal and exact $b=a$ (cusp) / $b=2a$ (flat dimple) curvature transition; Conchoid of Nicomedes constant asymptote segment $b$; **Steiner's (1857) 3-Cusped Deltoid** quartic, constant tangent-chord length $4a$, inscribed-circle midpoint, and orthogonal intercept tangents; Bifolium and Kampyle of Eudoxus rational quartics.
3. **Classical Sextics, Catacaustics, and Self-Similar Evolutes (Theorems 14–19):** Astroid sextic, sliding-ladder constant-length envelope, and Pythagorean arc-length differential; **Nephroid Coffee-Cup Catacaustic** (parallel rays reflected off the $4a$-circle envelope the nephroid); Ellipse evolute = stretched astroid (Lamé astroid); Parabola evolute = Neile's semicubical parabola and exact 3-normal cubic discriminant; Cardioid evolute = $(-1/3)$-scaled cardioid; Nephroid evolute = $(1/2)$-scaled $90^\circ$-rotated nephroid & Deltoid evolute = $3\times$-scaled rotated deltoid.
4. **Universal Algebraic Differential Geometry, Envelopes, Orthoptics, PH Cubics, and All-$d$ Curvature (Theorems 20–26):** Universal cleared evolute orthogonality & osculating radius $\|E-\kappa P\|^2 = s^3$; universal pedal orthogonality & distance law; universal quadratic line-family envelope discriminant $B^2-4AC=0$ & ordinary first-order (2-point) tangency contact; conic focal pedal = auxiliary circle & Monge orthoptic director circle $X^2+Y^2 = a^2+b^2$ (parabola directrix $X=-p$); Tusi couple collinearity & epicycloid/hypocycloid speed law; **Farouki–Sakkalis (1990) Pythagorean-Hodograph Cubics** (exact polynomial arc-length, curvature regularity, and rational offset); and universal all-dimension $d\in\mathbb{N}$ Frenet Lagrange–Cauchy–Binet curvature non-negativity and straight-line geodesic biconditional.

## Repository Structure

- `lean/ClassicalAlgebraicCurvesGeometry.lean` — 26 standalone zero-Mathlib Lean 4.36.0 theorems.
- `lean/AuditAxioms.lean` — 1:1 `#print axioms` audit across all 26 theorems.
- `scripts/verify_zero_float.py` — AST-enforced zero-float/zero-division SymPy verifier.
- `tests/test_classical_algebraic_curves.py` — AST-enforced `pytest` verification suite.
- `scripts/compute_fig1_coords.py` — Strictly isolated 35-digit `mpmath` Figure 1 coordinate generator.
- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf` — Publication-grade A4 manuscript.

## Reproduction

```bash
cd lean && lake build && lake env lean AuditAxioms.lean
cd .. && python scripts/verify_zero_float.py && pytest -v tests/test_classical_algebraic_curves.py
```
