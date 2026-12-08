"""Strict AST-audited zero-float and zero-division pytest suite for:
Exact Classical Algebraic Curves, Rational Parametrizations, Evolutes, Pedals, and Envelopes.
"""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT.joinpath("scripts")) not in sys.path:
    sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res_verifier = vzf.audit_zero_float_ast(ROOT.joinpath("scripts", "verify_zero_float.py"))
    res_tests = vzf.audit_zero_float_ast(Path(__file__).resolve())
    assert res_verifier["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res_verifier["violations"] == 0
    assert res_tests["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res_tests["violations"] == 0


def test_rational_cubics_exact() -> None:
    res = vzf.verify_section2_rational_cubics()
    assert all(res.values())


def test_classical_quartics_exact() -> None:
    res = vzf.verify_section3_classical_quartics()
    assert all(res.values())


def test_sextics_caustics_evolutes_exact() -> None:
    res = vzf.verify_section4_sextics_caustics_evolutes()
    assert all(res.values())


def test_universal_diffgeom_exact() -> None:
    res = vzf.verify_section5_universal_diffgeom()
    assert all(res.values())
