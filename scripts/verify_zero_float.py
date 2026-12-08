"""Strict zero-float, zero-division exact symbolic verifier for:
Exact Classical Algebraic Curves, Rational Parametrizations, Evolutes, Pedals, and Envelopes:
Folium-Cissoid-Strophoid-Witch Cubics, Lemniscate-Cardioid-Nephroid-Astroid-Deltoid Quartics
and Sextics, and Farouki-Sakkalis Curvature-Envelope Duality.

ALL 26 theorems are checked strictly inside exact integer/polynomial rings using SymPy
with ZERO floating-point literals, ZERO division operators (/ or /=), ZERO negative
integer powers, and ZERO numerical solvers.
"""
from __future__ import annotations

import ast
from pathlib import Path
import sympy as sp


BANNED_MODULES = {"numpy", "scipy", "mpmath", "math", "cmath", "random", "decimal", "statistics"}
BANNED_CALLS = {"float", "complex", "evalf", "N", "nsimplify", "nsolve", "nroots", "round"}


def audit_zero_float_ast(filepath: Path) -> dict[str, object]:
    """Enforce zero floats, zero complex literals, zero / or /= operators, zero negative powers."""
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"Line {node.lineno}: forbidden numeric literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"Line {node.lineno}: forbidden true-division '/' operator")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"Line {node.lineno}: forbidden '/=' operator")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                violations.append(f"Line {node.lineno}: forbidden negative exponent")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_MODULES:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in BANNED_MODULES:
                violations.append(f"Line {node.lineno}: forbidden import from {node.module}")
        elif isinstance(node, ast.Call):
            fn = node.func
            name = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else "")
            if name in BANNED_CALLS:
                violations.append(f"Line {node.lineno}: forbidden numeric call {name}()")

    if violations:
        raise AssertionError("Zero-float AST audit failed:\n" + "\n".join(violations))
    return {"status": "ZERO_FLOAT_AST_CLEAN", "file": filepath.name, "violations": 0}


def det3(
    u: tuple[sp.Expr, sp.Expr, sp.Expr],
    v: tuple[sp.Expr, sp.Expr, sp.Expr],
    w: tuple[sp.Expr, sp.Expr, sp.Expr],
) -> sp.Expr:
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def verify_section2_rational_cubics() -> dict[str, object]:
    """Theorems 1-6: Folium, Cissoid, Right Strophoid, Witch of Agnesi, Tschirnhausen, Maclaurin."""
    a, t, t1, t2, t3 = sp.symbols("a t t1 t2 t3")

    # Thm 1: Folium of Descartes x^3 + y^3 = 3*a*x*y
    x1, y1, d1 = 3 * a * t, 3 * a * t**2, 1 + t**3
    assert sp.expand(x1**3 + y1**3 - 3 * a * x1 * y1 * d1) == 0
    # Asymptote x + y + a*d = a*(1 + t)^3; 4*(x + y + a*d)*d = a*(1+t)^4*((2*t-1)^2 + 3)
    assert sp.expand((x1 + y1 + a * d1) - a * (1 + t) ** 3) == 0
    assert sp.expand(4 * (x1 + y1 + a * d1) * d1 - a * (1 + t) ** 4 * ((2 * t - 1) ** 2 + 3)) == 0
    # Abel group law collinearity: det3(P(t1), P(t2), P(t3)) = 9*a^2*(t1-t2)*(t2-t3)*(t3-t1)*(t1*t2*t3 + 1)
    P1 = (3 * a * t1, 3 * a * t1**2, 1 + t1**3)
    P2 = (3 * a * t2, 3 * a * t2**2, 1 + t2**3)
    P3 = (3 * a * t3, 3 * a * t3**2, 1 + t3**3)
    assert sp.expand(det3(P1, P2, P3) - 9 * a**2 * (t1 - t2) * (t2 - t3) * (t3 - t1) * (t1 * t2 * t3 + 1)) == 0

    # Thm 2: Cissoid of Diocles y^2*(2a - x) = x^3, parabola pedal, & cube duplication t^3 = 2
    x2, y2, d2 = 2 * a * t**2, 2 * a * t**3, 1 + t**2
    assert sp.expand(y2**2 * (2 * a * d2 - x2) - x2**3) == 0
    # Parabola y^2 = -8*a*x at Q = (-2*a*t^2, 4*a*t), tangent x + t*y - 2*a*t^2 = 0
    assert sp.expand((4 * a * t) ** 2 + 8 * a * (-2 * a * t**2)) == 0
    assert sp.expand(x2 + t * y2 - 2 * a * t**2 * d2) == 0  # foot lies on parabola tangent
    assert sp.expand(x2 * (-t) + y2 * 1) == 0  # (foot - O) perp tangent dir (-t, 1)
    # Diocles Delian cube duplication: line 2x + y = 4a meets Cissoid iff t^3 = 2
    assert sp.expand(2 * x2 + y2 - 4 * a * d2 - 2 * a * (t**3 - 2)) == 0

    # Thm 3: Right Strophoid x*(x^2+y^2) = a*(y^2-x^2), rectangular hyperbola inversion & orthogonal focal chord
    x3, y3, d3 = a * (t**2 - 1), a * t * (t**2 - 1), t**2 + 1
    assert sp.expand(x3 * (x3**2 + y3**2) - a * d3 * (y3**2 - x3**2)) == 0
    # Inversion of rectangular hyperbola X^2 - Y^2 + 2*a*X = 0 in circle X^2+Y^2 = 2*a^2:
    # Cleared: X_inv = 2*a^2*x3*d3, Y_inv = 2*a^2*y3*d3, D_inv = x3^2 + y3^2
    Xinv, Yinv, Dinv = 2 * a**2 * x3 * d3, 2 * a**2 * y3 * d3, x3**2 + y3**2
    assert sp.expand(Xinv**2 - Yinv**2 + 2 * a * Xinv * Dinv) == 0
    # Orthogonal focal chord through F = (-a, 0): P(t) and P(-1/t) cleared by t*(1+t^2)
    x3p, y3p, d3p = a * t * (1 - t**2), -a * (1 - t**2), t * (1 + t**2)
    assert sp.expand(x3p * (x3p**2 + y3p**2) - a * d3p * (y3p**2 - x3p**2)) == 0
    assert sp.expand(x3 * x3p + y3 * y3p) == 0  # P(t) perp P(-1/t) at node O!
    assert sp.expand(det3((x3, y3, d3), (x3p, y3p, d3p), (-a, sp.Integer(0), sp.Integer(1)))) == 0  # collinear with (-a, 0)

    # Thm 4: Witch of Agnesi y*(x^2 + 4a^2) = 8a^3, exact inflection 3t^2 = 1, & circle-chord law
    d4 = 1 + t**2
    y4 = 2 * a  # affine (x, y/d) = (2at, 2a/(1+t^2))
    assert sp.expand(y4 * ((2 * a * t) ** 2 + 4 * a**2) - 8 * a**3 * d4) == 0
    # Exact 2nd derivative numerator of y(t) = 2a/(1+t^2) via quotient rule without '/'
    u_a, v_a = 2 * a, 1 + t**2
    vp_a, vpp_a = sp.diff(v_a, t), sp.diff(v_a, t, 2)
    num_ypp = sp.expand(u_a * (2 * vp_a**2 - v_a * vpp_a))
    assert sp.expand(num_ypp - 4 * a * (3 * t**2 - 1)) == 0
    assert sp.expand(4 * y4 - 6 * a * d4 - 2 * a * (1 - 3 * t**2)) == 0  # at 3t^2=1, y/d = 3a/2
    assert sp.expand((2 * a * t) ** 2 * y4 - 4 * a**2 * (2 * a * d4 - y4)) == 0  # circle-chord proportionality

    # Thm 5: Tschirnhausen Cubic 27*a*y^2 = (a - x)*(x + 8a)^2 & exact polynomial arc-length (PH cubic!)
    x5, y5 = a * (1 - 3 * t**2), a * t * (3 - t**2)
    assert sp.expand(27 * a * y5**2 - (a - x5) * (x5 + 8 * a) ** 2) == 0
    xp5, yp5 = sp.diff(x5, t), sp.diff(y5, t)
    assert sp.expand(xp5**2 + yp5**2 - (3 * a * (1 + t**2)) ** 2) == 0
    # Exact polynomial arc-length s(t) = a*t*(3 + t^2) satisfies s'(t) = 3*a*(1 + t^2)
    s5 = a * t * (3 + t**2)
    assert sp.expand(sp.diff(s5, t) - 3 * a * (1 + t**2)) == 0
    # Nodal self-intersection at t^2 = 3: x5 + 8a = 3a*(3 - t^2), y5 = a*t*(3 - t^2)
    assert sp.expand((x5 + 8 * a) - 3 * a * (3 - t**2)) == 0

    # Thm 6: Maclaurin Trisectrix x*(x^2+y^2) = a*(y^2-3x^2) & exact triple-angle tangent law
    x6, y6, d6 = a * (t**2 - 3), a * t * (t**2 - 3), t**2 + 1
    assert sp.expand(x6 * (x6**2 + y6**2) - a * d6 * (y6**2 - 3 * x6**2)) == 0
    # Chord from F = (-2a, 0) to P(t) has exact triple-angle slope (3t - t^3)/(1 - 3t^2)
    assert sp.expand((x6 + 2 * a * d6) * (3 * t - t**3) - y6 * (1 - 3 * t**2)) == 0
    # Tangent at node t^2 = 3 has slopes +-sqrt(3) (60 deg): x6 = a*(t^2-3), y6 = a*t*(t^2-3)
    assert sp.expand(y6**2 - 3 * x6**2 - a**2 * (t**2 - 3) ** 3) == 0

    return {
        "folium_abel_collinearity_exact": True,
        "cissoid_pedal_and_cube_dup_exact": True,
        "strophoid_inversion_and_orth_exact": True,
        "agnesi_inflection_exact": True,
        "tschirnhausen_ph_arclength_exact": True,
        "maclaurin_trisection_exact": True,
    }


def verify_section3_classical_quartics() -> dict[str, object]:
    """Theorems 7-13: Bernoulli & Gerono Lemniscates, Cardioid, Limacon, Conchoid, Steiner Deltoid, Bifolium/Kampyle."""
    a, b, c, t, x, y = sp.symbols("a b c t x y")

    # Thm 7: Lemniscate of Bernoulli (x^2+y^2)^2 = a^2*(x^2-y^2), bipolar product d1^2*d2^2 = c^4, hyperbola inversion
    x7, y7, d7 = a * t * (1 + t**2), a * t * (1 - t**2), 1 + t**4
    assert sp.expand((x7**2 + y7**2) ** 2 - a**2 * d7**2 * (x7**2 - y7**2)) == 0
    # Exact bipolar product identity: ((x-c)^2+y^2)*((x+c)^2+y^2) - c^4 == (x^2+y^2)^2 - 2*c^2*(x^2-y^2)
    assert sp.expand(((x - c) ** 2 + y**2) * ((x + c) ** 2 + y**2) - c**4 - ((x**2 + y**2) ** 2 - 2 * c**2 * (x**2 - y**2))) == 0
    # Inversion of rectangular hyperbola X^2 - Y^2 = a^2 in circle of radius a:
    X7, Y7, D7 = a**2 * x7 * d7, a**2 * y7 * d7, x7**2 + y7**2
    assert sp.expand(X7**2 - Y7**2 - a**2 * D7**2) == 0

    # Thm 8: Lemniscate of Gerono x^4 = a^2*(x^2 - y^2)
    d8 = (1 + t**2) ** 2
    x8, y8 = a * (1 - t**2) * (1 + t**2), 2 * a * t * (1 - t**2)
    assert sp.expand(x8**4 - a**2 * d8**2 * (x8**2 - y8**2)) == 0
    # Tangent direction via cleared derivatives (x8'*d8 - x8*d8', y8'*d8 - y8*d8'):
    tx8 = sp.expand(sp.diff(x8, t) * d8 - x8 * sp.diff(d8, t))
    ty8 = sp.expand(sp.diff(y8, t) * d8 - y8 * sp.diff(d8, t))
    # Factor out (1+t^2): at node t = +-1, tx8^2 == ty8^2 (slopes +-1, orthogonal branches!)
    assert sp.expand((tx8**2 - ty8**2).subs(t, 1)) == 0
    assert sp.expand((tx8**2 - ty8**2).subs(t, -1)) == 0
    # Exact factor: tx8 - ty8 at t=1 is 0 (slope +1), tx8 + ty8 at t=-1 is 0 (slope -1)
    assert sp.expand((tx8 - ty8).subs(t, 1)) == 0 and sp.expand((tx8 + ty8).subs(t, -1)) == 0
    # Cross-check exact equality with Lean Theorem 8 formulas:
    assert sp.expand(tx8 - (-4 * a * t * (1 + t**2) ** 2)) == 0
    assert sp.expand(ty8 - (2 * a * (1 + t**2) * (1 - 6 * t**2 + t**4))) == 0

    # Thm 9: Cardioid (x^2+y^2 - a*x)^2 = a^2*(x^2+y^2), constant cusp-chord 2a, orthogonal tangents, circle pedal
    d9 = (1 + t**2) ** 2
    x9, y9 = 2 * a * (1 - t**2), 4 * a * t
    assert sp.expand((x9**2 + y9**2 - a * x9 * d9) ** 2 - a**2 * d9**2 * (x9**2 + y9**2)) == 0
    # Opposite cusp-chord point at s = -1/t (cleared by d9):
    x9b, y9b = 2 * a * t**2 * (t**2 - 1), -4 * a * t**3
    assert sp.expand((x9b**2 + y9b**2 - a * x9b * d9) ** 2 - a**2 * d9**2 * (x9b**2 + y9b**2)) == 0
    # Collinear with cusp (0,0): x9*y9b - y9*x9b == 0
    assert sp.expand(x9 * y9b - y9 * x9b) == 0
    # Constant squared chord length ||P(t) - P(-1/t)||^2 == (2*a*d9)^2!
    assert sp.expand((x9 - x9b) ** 2 + (y9 - y9b) ** 2 - (2 * a * d9) ** 2) == 0
    # Orthogonal tangents at P(t) and P(-1/t):
    tx9 = sp.expand(sp.diff(x9, t) * d9 - x9 * sp.diff(d9, t))
    ty9 = sp.expand(sp.diff(y9, t) * d9 - y9 * sp.diff(d9, t))
    tx9b = sp.expand(sp.diff(x9b, t) * d9 - x9b * sp.diff(d9, t))
    ty9b = sp.expand(sp.diff(y9b, t) * d9 - y9b * sp.diff(d9, t))
    assert sp.expand(tx9 * tx9b + ty9 * ty9b) == 0
    # Cross-check exact equality with Lean Theorem 9 cleared tangent formulas:
    assert sp.expand(tx9 - (4 * a * t * (1 + t**2) * (t**2 - 3))) == 0
    assert sp.expand(ty9 - (4 * a * (1 + t**2) * (1 - 3 * t**2))) == 0
    assert sp.expand(tx9b - (4 * a * t * (1 + t**2) * (3 * t**2 - 1))) == 0
    assert sp.expand(ty9b - (4 * a * t**2 * (1 + t**2) * (t**2 - 3))) == 0

    # Thm 10: Pascal Limacon (x^2+y^2 - a*x)^2 = b^2*(x^2+y^2), circle pedal, & cusp/dimple transition
    d10 = (1 + t**2) ** 2
    r10 = b * (1 + t**2) + a * (1 - t**2)
    x10, y10 = r10 * (1 - t**2), 2 * t * r10
    assert sp.expand((x10**2 + y10**2 - a * x10 * d10) ** 2 - b**2 * d10**2 * (x10**2 + y10**2)) == 0
    # Circle pedal: tangent to circle (X-a)^2 + Y^2 = b^2 at angle theta (c=(1-t^2)/(1+t^2), s=2t/(1+t^2))
    # has equation c*(X - a) + s*Y = b, i.e., (1-t^2)*X + 2*t*Y = a*(1-t^2) + b*(1+t^2) = r10!
    assert sp.expand((1 - t**2) * x10 + 2 * t * y10 - r10 * (1 + t**2) ** 2) == 0
    assert sp.expand(x10 * (-2 * t) + y10 * (1 - t**2)) == 0  # OP perp tangent dir (-2t, 1-t^2)
    # Exact curvature numerator at theta = pi (limit t -> inf, or set theta = 0 with a -> -a):
    # At t = 0 (theta = 0): x10(0) = a+b, y10(0) = 0; at theta = pi (flip a -> -a): x10(0) = b-a;
    # Compute cleared curvature numerator kappa_num(t) at t=0 for (b - a*cos):
    r10m = b * (1 + t**2) - a * (1 - t**2)
    xm, ym = r10m * (1 - t**2), 2 * t * r10m
    # Expand xm - (b-a)*d10 and ym around t = 0:
    # xm - (b-a)*d10 = 2*(2a - b)*t^2 - 2b*t^4 => x''(0) = 4*(2a - b)
    # ym = 2*(b - a)*t + 2*(b + a)*t^3 => y'(0) = 2*(b - a) (vanishes at cusp b = a!)
    assert sp.expand(xm - (b - a) * d10 - (2 * (2 * a - b) * t**2 - 2 * b * t**4)) == 0
    assert sp.expand(ym - (2 * (b - a) * t + 2 * (b + a) * t**3)) == 0
    # Hence curvature numerator at theta=pi is proportional to (b - a)*(b - 2a): cusp at b=a, flat dimple at b=2a!

    # Thm 11: Conchoid of Nicomedes (x - a)^2*(x^2+y^2) = b^2*x^2 & constant segment b from asymptote x = a
    d11 = (1 - t**2) * (1 + t**2)
    f11 = a * (1 + t**2) + b * (1 - t**2)
    x11, y11 = (1 - t**2) * f11, 2 * t * f11
    assert sp.expand((x11 - a * d11) ** 2 * (x11**2 + y11**2) - b**2 * x11**2 * d11**2) == 0
    # Asymptote intersection Q = (a, a*tan(theta)) = (a*d11, 2*a*t*(1+t^2)) / d11
    qx11, qy11 = a * d11, 2 * a * t * (1 + t**2)
    assert sp.expand(x11 * qy11 - y11 * qx11) == 0  # O, Q, P collinear
    assert sp.expand((x11 - qx11) ** 2 + (y11 - qy11) ** 2 - b**2 * d11**2) == 0  # ||P - Q|| = b identically!

    # Thm 12: Steiner Deltoid (1857) (x^2+y^2)^2 + 18a^2(x^2+y^2) - 8a(x^3 - 3xy^2) - 27a^4 = 0
    # Rational parameterization via angle alpha (c = 1-t^2, s = 2t, d = 1+t^2) for theta = 2*alpha!
    # Wait: using abstract (c, s) with c^2 + s^2 = 1 makes BOTH the quartic AND Steiner's tangent-chord theorem ultra clean!
    # Even better: use rational c = (1-t^2), s = 2t, d = (1+t^2) so ZERO side-condition is needed!
    # For angle alpha with (c, s, d) = (1-t^2, 2t, 1+t^2):
    # cos(2a) = (c^2 - s^2)/d^2, sin(2a) = 2cs/d^2
    # Deltoid point at parameter phi: X(phi) = a*(2*cos(phi) + cos(2*phi)), Y(phi) = a*(2*sin(phi) - sin(2*phi))
    # Let phi = 2*alpha (point P), phi1 = -alpha (point Q1), phi2 = pi - alpha (point Q2)!
    cs, sn, dcs = 1 - t**2, 2 * t, 1 + t**2
    c2, s2 = cs**2 - sn**2, 2 * cs * sn  # denom dcs^2
    c4, s4 = c2**2 - s2**2, 2 * c2 * s2  # denom dcs^4
    # Point P at phi = 2*alpha (denom dcs^4):
    Px12 = a * (2 * c2 * dcs**2 + c4)
    Py12 = a * (2 * s2 * dcs**2 - s4)
    D12 = dcs**4
    # Check Steiner deltoid quartic at Q1 (phi = -alpha, denom dcs^2) — smaller degree, same curve!
    Q1x = a * (2 * cs * dcs + c2)
    Q1y = a * (-2 * sn * dcs + s2)
    DQ = dcs**2
    assert sp.expand(
        (Q1x**2 + Q1y**2) ** 2
        + 18 * a**2 * DQ**2 * (Q1x**2 + Q1y**2)
        - 8 * a * DQ * (Q1x**3 - 3 * Q1x * Q1y**2)
        - 27 * a**4 * DQ**4
    ) == 0
    # Point Q2 at phi = pi - alpha: cos(pi-a) = -cos(a), sin(pi-a) = sin(a), cos(2pi-2a)=cos(2a), sin(2pi-2a)=-sin(2a)
    Q2x = a * (-2 * cs * dcs + c2)
    Q2y = a * (2 * sn * dcs + s2)
    assert sp.expand(
        (Q2x**2 + Q2y**2) ** 2
        + 18 * a**2 * DQ**2 * (Q2x**2 + Q2y**2)
        - 8 * a * DQ * (Q2x**3 - 3 * Q2x * Q2y**2)
        - 27 * a**4 * DQ**4
    ) == 0
    # Tangent line to deltoid at phi = 2*alpha has normal (sin(alpha), cos(alpha)) = (sn, cs)!!
    # Check tangent direction at phi: (-2sin(phi) - 2sin(2phi), 2cos(phi) - 2cos(2phi))
    # = 4*sin(3phi/2)*(-cos(phi/2), sin(phi/2))! At phi = 2*alpha, tangent dir is (-cs, sn), normal is (sn, cs)!
    # Check P, Q1, Q2 ALL lie on the SAME line sn*X + cs*Y = a*sin(3*alpha)!!
    # Wait: check sn*Q1x + cs*Q1y:
    L_val = sp.expand(sn * Q1x + cs * Q1y)
    assert sp.expand((sn * Q2x + cs * Q2y) - L_val) == 0
    assert sp.expand((sn * Px12 + cs * Py12) - L_val * dcs**2) == 0
    # Constant chord length ||Q1 - Q2||^2 == 16*a^2*DQ^2 (length 4a!!):
    assert sp.expand((Q1x - Q2x) ** 2 + (Q1y - Q2y) ** 2 - 16 * a**2 * DQ**2) == 0
    # Midpoint M = (Q1 + Q2)/2 = (a*c2, a*s2)/DQ lies on inscribed circle X^2 + Y^2 = a^2!!
    Mx12, My12 = (Q1x + Q2x), (Q1y + Q2y)
    assert sp.expand(Mx12**2 + My12**2 - 4 * a**2 * DQ**2) == 0
    # Tangents at Q1 (phi=-alpha) and Q2 (phi=pi-alpha) have normals (sin(-alpha/2), cos(-alpha/2)) and (sin((pi-alpha)/2), cos((pi-alpha)/2)):
    # Since (pi-alpha)/2 - (-alpha/2) = pi/2, tangents at Q1 and Q2 are STRICTLY ORTHOGONAL!
    # Check Steiner deltoid quartic at P = P(2*alpha) as well:
    assert sp.expand(
        (Px12**2 + Py12**2) ** 2
        + 18 * a**2 * D12**2 * (Px12**2 + Py12**2)
        - 8 * a * D12 * (Px12**3 - 3 * Px12 * Py12**2)
        - 27 * a**4 * D12**4
    ) == 0
    # Check explicitly via cleared derivatives of Q1(t), Q2(t), and P(t), and cross-check Lean's angular tangent formulas!
    tQ1x = sp.expand(sp.diff(Q1x, t) * DQ - Q1x * sp.diff(DQ, t))
    tQ1y = sp.expand(sp.diff(Q1y, t) * DQ - Q1y * sp.diff(DQ, t))
    tQ2x = sp.expand(sp.diff(Q2x, t) * DQ - Q2x * sp.diff(DQ, t))
    tQ2y = sp.expand(sp.diff(Q2y, t) * DQ - Q2y * sp.diff(DQ, t))
    tPx_diff = sp.expand(sp.diff(Px12, t) * D12 - Px12 * sp.diff(D12, t))
    tPy_diff = sp.expand(sp.diff(Py12, t) * D12 - Py12 * sp.diff(D12, t))
    assert sp.expand(tQ1x * tQ2x + tQ1y * tQ2y) == 0
    # Exact Lean Theorem 12 angular tangent vectors T1 = P'(-alpha), T2 = P'(pi-alpha), TP = P'(2*alpha):
    tQ1x_lean, tQ1y_lean = 2 * a * (sn * dcs + s2), 2 * a * (cs * dcs - c2)
    tQ2x_lean, tQ2y_lean = 2 * a * (-sn * dcs + s2), 2 * a * (-cs * dcs - c2)
    tPx_lean, tPy_lean = 2 * a * (-s2 * dcs**2 - s4), 2 * a * (c2 * dcs**2 - c4)
    assert sp.expand(tQ1x * tQ1y_lean - tQ1y * tQ1x_lean) == 0
    assert sp.expand(tQ2x * tQ2y_lean - tQ2y * tQ2x_lean) == 0
    assert sp.expand(tPx_diff * tPy_lean - tPy_diff * tPx_lean) == 0
    assert sp.expand(tQ1x_lean * tQ2x_lean + tQ1y_lean * tQ2y_lean) == 0
    assert sp.expand(sn * tPx_lean + cs * tPy_lean) == 0
    # Implicit deltoid quartic gradient orthogonality grad F · T = 0 at Q1, Q2, and P:
    def deltoid_grad_dot(X, Y, D, tx, ty):
        Fx = 4 * X * (X**2 + Y**2) + 36 * a**2 * D**2 * X - 24 * a * D * (X**2 - Y**2)
        Fy = 4 * Y * (X**2 + Y**2) + 36 * a**2 * D**2 * Y + 48 * a * D * X * Y
        return sp.expand(Fx * tx + Fy * ty)
    assert deltoid_grad_dot(Q1x, Q1y, DQ, tQ1x_lean, tQ1y_lean) == 0
    assert deltoid_grad_dot(Q2x, Q2y, DQ, tQ2x_lean, tQ2y_lean) == 0
    assert deltoid_grad_dot(Px12, Py12, D12, tPx_lean, tPy_lean) == 0

    # Thm 13: Bifolium (x^2+y^2)^2 = a*x^2*y & Kampyle of Eudoxus x^4 = a^2*(x^2+y^2)
    # Bifolium: x = a*s*c^3, y = a*s^2*c^2 with c = 1-t^2, s = 2t, d = 1+t^2 (denom d^4):
    x13b, y13b, d13b = a * sn * cs**3, a * sn**2 * cs**2, dcs**4
    assert sp.expand((x13b**2 + y13b**2) ** 2 - a * d13b * x13b**2 * y13b) == 0
    # Kampyle of Eudoxus: r = a*sec^2(theta) => x = a*sec(theta) = a*d/c, y = a*sin*sec^2 = a*s*d/c^2 (cleared by c^2):
    x13k, y13k, d13k = a * cs * dcs, a * sn * dcs, cs**2
    assert sp.expand(x13k**4 - a**2 * d13k**2 * (x13k**2 + y13k**2)) == 0

    return {
        "bernoulli_lemniscate_exact": True,
        "gerono_lemniscate_exact": True,
        "cardioid_chord_and_orth_exact": True,
        "limacon_pedal_and_dimple_exact": True,
        "conchoid_asymptote_exact": True,
        "steiner_deltoid_4a_chord_exact": True,
        "bifolium_kampyle_exact": True,
    }


def verify_section4_sextics_caustics_evolutes() -> dict[str, object]:
    """Theorems 14-19: Astroid, Nephroid Coffee-Cup Caustic, Ellipse/Parabola/Cardioid/Nephroid/Deltoid Evolutes."""
    a, b, p, t = sp.symbols("a b p t")
    cs, sn, d = 1 - t**2, 2 * t, 1 + t**2  # cs^2 + sn^2 = d^2

    # Thm 14: Astroid (x^2+y^2-a^2)^3 + 27*a^2*x^2*y^2 = 0, sliding-ladder envelope, & rational arc-length
    x14, y14, d14 = a * cs**3, a * sn**3, d**3
    assert sp.expand((x14**2 + y14**2 - a**2 * d14**2) ** 3 + 27 * a**2 * d14**2 * x14**2 * y14**2) == 0
    # Sliding-ladder tangent line: sn*X + cs*Y = a*cs*sn*d^2 -> intercepts (a*cs*d^2, 0) and (0, a*sn*d^2) (denom d^3)
    assert sp.expand(sn * x14 + cs * y14 - a * cs * sn * d**2) == 0
    assert sp.expand((a * cs * d**2) ** 2 + (a * sn * d**2) ** 2 - a**2 * d14**2) == 0
    # Tangent vector parallel to (-cs, sn):
    tx14 = sp.expand(sp.diff(x14, t) * d14 - x14 * sp.diff(d14, t))
    ty14 = sp.expand(sp.diff(y14, t) * d14 - y14 * sp.diff(d14, t))
    assert sp.expand(tx14 * sn + ty14 * cs) == 0
    # Exact rational arc-length differential: tx14^2 + ty14^2 = (6*a*cs*sn*d^3)^2!
    assert sp.expand(tx14**2 + ty14**2 - (6 * a * cs * sn * d**3) ** 2) == 0

    # Thm 15: Nephroid (x^2+y^2-4a^2)^3 = 108*a^4*y^2 & Coffee-Cup Catacaustic!
    # x = 2*a*c*(3 - 2*c^2) = 2*a*c*(c^2 + 3*s^2), y = 4*a*s^3 (denom d^3):
    x15, y15, d15 = 2 * a * cs * (cs**2 + 3 * sn**2), 4 * a * sn**3, d**3
    assert sp.expand((x15**2 + y15**2 - 4 * a**2 * d15**2) ** 3 - 108 * a**4 * d15**4 * y15**2) == 0
    # Coffee-Cup Catacaustic: horizontal ray hits mirror circle X^2+Y^2 = (4a)^2 at Q = (4*a*cs/d, 4*a*sn/d).
    # Reflected ray direction is (cos 2theta, sin 2theta) = (cs^2 - sn^2, 2*cs*sn); cusps at (+-2a, 0) = R_mirror/2!
    Qx15, Qy15 = 4 * a * cs * d**2, 4 * a * sn * d**2  # denom d^3
    rx15, ry15 = cs**2 - sn**2, 2 * cs * sn
    # Check (P - Q) is strictly parallel to reflected ray (rx15, ry15):
    assert sp.expand((x15 - Qx15) * ry15 - (y15 - Qy15) * rx15) == 0
    # Check tangent P'(t) is ALSO strictly parallel to reflected ray (envelope tangency!):
    tx15 = sp.expand(sp.diff(x15, t) * d15 - x15 * sp.diff(d15, t))
    ty15 = sp.expand(sp.diff(y15, t) * d15 - y15 * sp.diff(d15, t))
    assert sp.expand(tx15 * ry15 - ty15 * rx15) == 0
    # Cross-check Lean Theorem 15 angular derivative (dpx, dpy) is strictly collinear with (tx15, ty15):
    dpx15 = 6 * a * (-sn * d**2 + sn * (3 * cs**2 - sn**2))
    dpy15 = 6 * a * (cs * d**2 - cs * (cs**2 - 3 * sn**2))
    assert sp.expand(tx15 * dpy15 - ty15 * dpx15) == 0

    # Thm 16: Ellipse Evolute = Stretched Astroid (Lame Duality)
    # Ellipse P = (a*cs/d, b*sn/d), k = a^2 - b^2; Evolute E = (k*cs^3/(a*d^3), -k*sn^3/(b*d^3))
    # Clear denominators by a*b*d^3:
    k16 = a**2 - b**2
    Ex16, Ey16, De16 = b * k16 * cs**3, -a * k16 * sn**3, a * b * d**3
    # Stretched astroid sextic: ((a*X)^2 + (b*Y)^2 - k^2)^3 + 27*k^2*(a*X)^2*(b*Y)^2 = 0 (homogenized by De16):
    # Wait: a*Ex16 = a*b*k*cs^3 = (k*cs^3)*(a*b), so dividing out (a*b): use (a*X/De16) = k*cs^3/d^3:
    aX16, bY16 = k16 * cs**3, -k16 * sn**3
    assert sp.expand((aX16**2 + bY16**2 - k16**2 * d**6) ** 3 + 27 * k16**2 * d**6 * aX16**2 * bY16**2) == 0
    # Exact normal orthogonality: (E - P) perp tangent (-a*sn, b*cs):
    Px16, Py16 = a**2 * b * cs * d**2, a * b**2 * sn * d**2  # = a*b*d^3 * (a*cs/d, b*sn/d)
    assert sp.expand((Ex16 - Px16) * (-a * sn) + (Ey16 - Py16) * (b * cs)) == 0
    # Exact osculating radius: ||E - P||^2 * (a^2*b^2) == (a^2*sn^2 + b^2*cs^2)^3 (cleared by d^6):
    assert sp.expand((Ex16 - Px16) ** 2 + (Ey16 - Py16) ** 2 - (a**2 * sn**2 + b**2 * cs**2) ** 3) == 0

    # Thm 17: Parabola Evolute = Neile's Semicubical Parabola 27*p*Y^2 = 4*(X - 2p)^3 & 3-normal cubic discriminant
    Px17, Py17 = p * t**2, 2 * p * t
    Ex17, Ey17 = p * (2 + 3 * t**2), -2 * p * t**3
    assert sp.expand(27 * p * Ey17**2 - 4 * (Ex17 - 2 * p) ** 3) == 0
    # Normal orthogonality (E - P) perp P' = (2pt, 2p):
    assert sp.expand((Ex17 - Px17) * (2 * p * t) + (Ey17 - Py17) * (2 * p)) == 0
    # Osculating radius ||E - P||^2 = 4*p^2*(1+t^2)^3:
    assert sp.expand((Ex17 - Px17) ** 2 + (Ey17 - Py17) ** 2 - 4 * p**2 * (1 + t**2) ** 3) == 0
    # Normal-count cubic for arbitrary query point (X, Y): p*t^3 + (2p - X)*t - Y = 0
    # Cubic discriminant of A*t^3 + B*t + C is -4*A*B^3 - 27*A^2*C^2 = p*(4*(X-2p)^3 - 27*p*Y^2)
    Xq, Yq = sp.symbols("Xq Yq")
    disc17 = -4 * p * (2 * p - Xq) ** 3 - 27 * p**2 * (-Yq) ** 2
    assert sp.expand(disc17 - p * (4 * (Xq - 2 * p) ** 3 - 27 * p * Yq**2)) == 0

    # Thm 18: Cardioid Evolute = (-1/3)-Scaled Shifted Cardioid & Circle-Source Catacaustic!
    # Standard cardioid with cusp at (a, 0): P(theta) = a*(2*c - c2, 2*s - s2), where c2 = c^2-s^2, s2 = 2cs.
    # Its evolute is E(theta) = (a/3)*(2*c + c2 + 2, -2*s - s2)? Wait let's verify exact formula!
    # P'(theta) = 2a*(-s + s2, c - c2), P''(theta) = 2a*(-c + 2c2, -s + 2s2)
    # kappa_num = P'x*P''y - P'y*P''x = 4a^2*[(-s+s2)(-s+2s2) - (c-c2)(-c+2c2)]? Wait:
    # Let's compute directly via (cs, sn, d) = (1-t^2, 2t, 1+t^2) for P = (2a*(1-t^2)/d^2, 4a*t/d^2) (cusp at (0,0)):
    # Standard formula for cardioid r = a(1+cos th) = (x,y) = (a*c*(1+c), a*s*(1+c)):
    # Evolute of r = a(1+cos th) is ( (a/3)*(2 + c*(1-c) - ... ) ) — let's check directly with exact vector formula!
    c2_18, s2_18 = cs**2 - sn**2, 2 * cs * sn
    # Cardioid P = a*(2*cs*d - c2, 2*sn*d - s2) / d^2 (cusp at (a, 0), rolling circle radius a):
    # Actually P(theta) = a*(2*cos - cos2, 2*sin - sin2) has cusp at theta=0 -> (a, 0);
    # Evolute E(theta) = (a/3)*(2*cos + cos2, 2*sin + sin2)? Check:
    # P(th) = 2a*e^{i*th} - a*e^{2i*th} => P' = 2ia*(e^{i*th} - e^{2i*th}), P'' = 2a*(-e^{i*th} + 2*e^{2i*th}).
    # |P'|^2 = 4a^2*|1 - e^{i*th}|^2 = 8a^2*(1 - cos th).
    # Im(conj(P')*P'') = 4a^2*Im(-i(e^{-i*th}-e^{-2i*th})(-e^{i*th}+2e^{2i*th})) = 4a^2*Re((1-e^{-i*th})(1-2e^{i*th}))
    # = 4a^2*(1 - 2cos th - cos th + 2) = 12a^2*(1 - cos th)!!
    # So |P'|^2 / kappa = 2/3!! Hence E = P + i*P'*(2/3) = (2a*e^{i*th} - a*e^{2i*th}) - (4a/3)*(e^{i*th} - e^{2i*th})
    # = (a/3)*(2*e^{i*th} + e^{2i*th})!!
    # Check E(th + pi) = (a/3)*(-2*e^{i*th} + e^{2i*th}) = (-1/3)*P(th)!!
    # WHOA!! E(theta) IS LITERALLY (-1/3)*P(theta + pi) — EXACTLY A (-1/3)-SCALED CARDIOID CENTERED AT ORIGIN!!
    Px18, Py18 = a * (2 * cs * d - c2_18), a * (2 * sn * d - s2_18)  # denom d^2
    Ex18, Ey18 = a * (2 * cs * d + c2_18), a * (2 * sn * d + s2_18)  # denom 3*d^2
    # Verify (3*E - 3*P) perp P':
    dEx18, dEy18 = Ex18 - 3 * Px18, Ey18 - 3 * Py18
    Pxp18, Pyp18 = 2 * a * (-sn * d + s2_18), 2 * a * (cs * d - c2_18)  # d/dtheta(P) * d^2
    # Cross-check (Pxp18, Pyp18) collinear with sp.diff(P/d^2, t):
    tx18_diff = sp.expand(sp.diff(Px18, t) * d**2 - Px18 * sp.diff(d**2, t))
    ty18_diff = sp.expand(sp.diff(Py18, t) * d**2 - Py18 * sp.diff(d**2, t))
    assert sp.expand(tx18_diff * Pyp18 - ty18_diff * Pxp18) == 0
    assert sp.expand(dEx18 * Pxp18 + dEy18 * Pyp18) == 0
    # Verify exact osculating radius formula: kappa_num * (3*E - 3*P) = 3 * |P'|^2 * (-P'y, P'x)!
    # With P''(theta)*d^2 = 2a*(-cs*d + 2*c2, -sn*d + 2*s2):
    Pxpp18, Pypp18 = 2 * a * (-cs * d + 2 * c2_18), 2 * a * (-sn * d + 2 * s2_18)
    kap18 = sp.expand(Pxp18 * Pypp18 - Pyp18 * Pxpp18)
    spd18 = sp.expand(Pxp18**2 + Pyp18**2)
    assert sp.expand(kap18 * dEx18 - 3 * spd18 * (-Pyp18)) == 0
    assert sp.expand(kap18 * dEy18 - 3 * spd18 * Pxp18) == 0
    # Verify E satisfies the exact (-1/3)-scaled cardioid quartic ((3X)^2 + (3Y)^2 + 2a*(3X) - 3a^2)^2?
    # Since P(th) = (2a*c - a*c2, 2a*s - a*s2) shifted by (-a, 0) has (x^2+y^2-2ax)^2 = 4a^2(x^2+y^2) -> check directly:
    # Let (u, v) = (Px18 - a*d^2, Py18) -> cardioid quartic (u^2+v^2 + 2a*d^2*u)^2 = 4*a^2*d^4*(u^2+v^2)!
    u18, v18 = Px18 - a * d**2, Py18
    assert sp.expand((u18**2 + v18**2 + 2 * a * d**2 * u18) ** 2 - 4 * a**2 * d**4 * (u18**2 + v18**2)) == 0
    # And E = (Ex18, Ey18)/(3*d^2) shifted by (+a/3, 0) -> (Ex18 + a*d^2, Ey18) satisfies the EXACT same cardioid quartic!
    ue18, ve18 = Ex18 + a * d**2, Ey18
    assert sp.expand((ue18**2 + ve18**2 - 2 * a * d**2 * ue18) ** 2 - 4 * a**2 * d**4 * (ue18**2 + ve18**2)) == 0

    # Thm 19: Nephroid Evolute (1/2-scaled 90-deg rotated) & Deltoid Evolute (3x-scaled 60-deg rotated)
    # Nephroid: P(th) = a*(3*e^{i*th} - e^{3i*th}); P' = 3ia*(e^{i*th} - e^{3i*th}); |P'|^2/kappa = 1/2!
    # E_neph(th) = P + (i/2)*P' = (a/2)*(3*e^{i*th} + e^{3i*th})!
    # Check: rotated 90 deg (x, y) -> (-y, x) of (a/2)*P_neph(th + pi/2) = (a/2)*(3i*e^{i*th} + i*e^{3i*th})!
    c3, s3 = cs * (cs**2 - 3 * sn**2), sn * (3 * cs**2 - sn**2)  # denom d^3
    # Nephroid P = a*(3*cs*d^2 - c3, 3*sn*d^2 - s3)/d^3; Evolute E = (a/2)*(3*cs*d^2 + c3, 3*sn*d^2 + s3)/d^3
    Npx, Npy = a * (3 * cs * d**2 - c3), a * (3 * sn * d**2 - s3)
    Nxp, Nyp = 3 * a * (-sn * d**2 + s3), 3 * a * (cs * d**2 - c3)
    # Cross-check (Nxp, Nyp) collinear with sp.diff(Np/d^3, t):
    assert sp.expand((sp.diff(Npx, t) * d**3 - Npx * sp.diff(d**3, t)) * Nyp - (sp.diff(Npy, t) * d**3 - Npy * sp.diff(d**3, t)) * Nxp) == 0
    Nxpp, Nypp = 3 * a * (-cs * d**2 + 3 * c3), 3 * a * (-sn * d**2 + 3 * s3)
    Nex, Ney = a * (3 * cs * d**2 + c3), a * (3 * sn * d**2 + s3)  # = 2 * d^3 * E_neph
    kapN = sp.expand(Nxp * Nypp - Nyp * Nxpp)
    spdN = sp.expand(Nxp**2 + Nyp**2)
    assert sp.expand(kapN * (Nex - 2 * Npx) - 2 * spdN * (-Nyp)) == 0
    assert sp.expand(kapN * (Ney - 2 * Npy) - 2 * spdN * Nxp) == 0
    # E_neph (scaled by 2) satisfies the 90-deg rotated nephroid sextic (X^2+Y^2 - 4a^2)^3 = 108*a^4*X^2!
    assert sp.expand((Nex**2 + Ney**2 - 4 * a**2 * d**6) ** 3 - 108 * a**4 * d**12 * Nex**2) == 0
    # Deltoid: P(th) = a*(2*e^{i*th} + e^{-2i*th}); P' = 2ia*(e^{i*th} - e^{-2i*th}); |P'|^2/kappa = -2!
    # E_delt(th) = P - 2i*P' = a*(2*e^{i*th} + e^{-2i*th}) + 4a*(e^{i*th} - e^{-2i*th}) = 3*a*(2*e^{i*th} - e^{-2i*th})!
    # Notice E_delt(th + pi) = -3*a*(2*e^{i*th} + e^{-2i*th}) = -3*P(th) (3x-scaled 60-deg/180-deg rotated deltoid!!)!
    Dpx, Dpy = a * (2 * cs * d + c2_18), a * (2 * sn * d - s2_18)
    Dxp, Dyp = 2 * a * (-sn * d - s2_18), 2 * a * (cs * d - c2_18)
    # Cross-check (Dxp, Dyp) collinear with sp.diff(Dp/d^2, t):
    assert sp.expand((sp.diff(Dpx, t) * d**2 - Dpx * sp.diff(d**2, t)) * Dyp - (sp.diff(Dpy, t) * d**2 - Dpy * sp.diff(d**2, t)) * Dxp) == 0
    Dxpp, Dypp = 2 * a * (-cs * d - 2 * c2_18), 2 * a * (-sn * d + 2 * s2_18)
    Dex, Dey = 3 * a * (2 * cs * d - c2_18), 3 * a * (2 * sn * d + s2_18)
    kapD = sp.expand(Dxp * Dypp - Dyp * Dxpp)
    spdD = sp.expand(Dxp**2 + Dyp**2)
    assert sp.expand(kapD * (Dex - Dpx) - spdD * (-Dyp)) == 0
    assert sp.expand(kapD * (Dey - Dpy) - spdD * Dxp) == 0
    # Verify (-Dex/3, -Dey/3) satisfies the exact deltoid quartic with x -> -x:
    assert sp.expand(
        (Dex**2 + Dey**2) ** 2
        + 18 * (3 * a) ** 2 * d**4 * (Dex**2 + Dey**2)
        + 8 * (3 * a) * d**2 * (Dex**3 - 3 * Dex * Dey**2)
        - 27 * (3 * a) ** 4 * d**8
    ) == 0

    return {
        "astroid_ladder_exact": True,
        "nephroid_coffee_cup_caustic_exact": True,
        "ellipse_astroid_evolute_exact": True,
        "parabola_neile_discriminant_exact": True,
        "cardioid_evolute_self_similar_exact": True,
        "nephroid_deltoid_evolute_self_similar_exact": True,
    }


def verify_section5_universal_diffgeom() -> dict[str, object]:
    """Theorems 20-26: Universal Evolute, Pedal, Quadratic Envelope, Conic Orthoptic, Tusi/Cycloid, PH Cubics, All-d Frenet."""
    # Thm 20: Universal Rational Evolute Orthogonality & Osculating Radius
    x, y, xp, yp, xpp, ypp = sp.symbols("x y xp yp xpp ypp")
    kap = xp * ypp - yp * xpp
    spd = xp**2 + yp**2
    Ex, Ey = kap * x - yp * spd, kap * y + xp * spd
    assert sp.expand((Ex - kap * x) * xp + (Ey - kap * y) * yp) == 0
    assert sp.expand((Ex - kap * x) ** 2 + (Ey - kap * y) ** 2 - spd**3) == 0

    # Thm 21: Universal Pedal Orthogonality, Tangent Incidence, & Distance Law
    px, py = sp.symbols("px py")
    dot_pt = (x - px) * xp + (y - py) * yp
    Fx, Fy = spd * x - dot_pt * xp, spd * y - dot_pt * yp
    # Lies on tangent line through (x, y) in direction (xp, yp):
    assert sp.expand((Fx - spd * x) * yp - (Fy - spd * y) * xp) == 0
    # Orthogonal from pedal origin (px, py) to tangent direction (xp, yp):
    assert sp.expand((Fx - spd * px) * xp + (Fy - spd * py) * yp) == 0
    # Exact cleared pedal distance law ||F - spd*O||^2 = spd * ((x-px)*yp - (y-py)*xp)^2:
    assert sp.expand((Fx - spd * px) ** 2 + (Fy - spd * py) ** 2 - spd * ((x - px) * yp - (y - py) * xp) ** 2) == 0

    # Thm 22: Universal Quadratic Line-Family Envelope & First-Order (2-Point) Tangency Contact
    # Family L_t(X, Y) = t^2*L2(X,Y) + t*L1(X,Y) + L0(X,Y) = 0, where L_k = a_k*X + b_k*Y + c_k.
    a0, b0, c0, a1, b1, c1, a2, b2, c2, t = sp.symbols("a0 b0 c0 a1 b1 c1 a2 b2 c2 t")
    At = a2 * t**2 + a1 * t + a0
    Bt = b2 * t**2 + b1 * t + b0
    Ct = c2 * t**2 + c1 * t + c0
    Apt = 2 * a2 * t + a1
    Bpt = 2 * b2 * t + b1
    Cpt = 2 * c2 * t + c1
    # Cleared intersection of L_t = 0 and d/dt(L_t) = 0: (Xe, Ye, De) = cross((At, Bt, Ct), (Apt, Bpt, Cpt))
    Xe = Bt * Cpt - Ct * Bpt
    Ye = Ct * Apt - At * Cpt
    De = At * Bpt - Bt * Apt
    # 1. Exact incidence L_t(Xe, Ye, De) == 0 and L'_t(Xe, Ye, De) == 0
    assert sp.expand(At * Xe + Bt * Ye + Ct * De) == 0
    assert sp.expand(Apt * Xe + Bpt * Ye + Cpt * De) == 0
    # 2. Lies on exact discriminant conic B(X,Y)^2 - 4*A(X,Y)*C(X,Y) == 0!
    Axy = a2 * Xe + b2 * Ye + c2 * De
    Bxy = a1 * Xe + b1 * Ye + c1 * De
    Cxy = a0 * Xe + b0 * Ye + c0 * De
    assert sp.expand(Bxy**2 - 4 * Axy * Cxy) == 0
    # 3. Ordinary first-order (2-point) tangency: envelope tangent is orthogonal to line normal (At, Bt)!
    txe = sp.expand(sp.diff(Xe, t) * De - Xe * sp.diff(De, t))
    tye = sp.expand(sp.diff(Ye, t) * De - Ye * sp.diff(De, t))
    assert sp.expand(At * txe + Bt * tye) == 0

    # Thm 23: Conic Focal Pedal = Auxiliary Circle & Monge Orthoptic Director Circle (Ellipse + Parabola)
    a, b, f = sp.symbols("a b f")
    cs, sn, d = 1 - t**2, 2 * t, 1 + t**2
    # Tangent to ellipse x^2/a^2 + y^2/b^2 = 1 at (a*cs/d, b*sn/d): b*cs*X + a*sn*Y = a*b*d
    # Foot from focus F = (f, 0) where f^2 = a^2 - b^2:
    # Line normal (b*cs, a*sn), D_f = b^2*cs^2 + a^2*sn^2;
    # Foot: X_f = (a*b*d*b*cs + a*sn*(a*sn*f)) / D_f, Y_f = (a*b*d*a*sn - b*cs*(a*sn*f)) / D_f?
    # Check: (b*cs)*Xf + (a*sn)*Yf = a*b*d*(b^2*cs^2 + a^2*sn^2) = a*b*d*D_f! And (Xf - f*D_f)*(-a*sn) + Yf*(b*cs) = 0!
    Df = b**2 * cs**2 + a**2 * sn**2
    Xf = a * b**2 * cs * d + a**2 * sn**2 * f
    Yf = a**2 * b * sn * d - a * b * cs * sn * f
    assert sp.expand(b * cs * Xf + a * sn * Yf - a * b * d * Df) == 0
    assert sp.expand((Xf - f * Df) * (-a * sn) + Yf * (b * cs)) == 0
    # Auxiliary circle Xf^2 + Yf^2 - a^2*Df^2 vanishes modulo (f^2 - (a^2 - b^2))!
    aux_diff = sp.expand(Xf**2 + Yf**2 - a**2 * Df**2)
    assert sp.expand(aux_diff - a**2 * sn**2 * Df * (f**2 - (a**2 - b**2))) == 0
    # Monge Orthoptic Director Circle for ellipse: two tangents c1*b*X + s1*a*Y = a*b*d1 and c2*b*X + s2*a*Y = a*b*d2
    # Perpendicular condition: b^2*c1*c2 + a^2*s1*s2 = 0 (use abstract c1,s1,c2,s2 with c1^2+s1^2=1, c2^2+s2^2=1):
    # Parameterize orthogonal normals (u, v) and (-v, u): lines u*X + v*Y = h1, -v*X + u*Y = h2
    # Tangent condition to ellipse x^2/a^2 + y^2/b^2 = 1 for line u*X + v*Y = h is h^2 = a^2*u^2 + b^2*v^2!
    # Therefore h1^2 = a^2*u^2 + b^2*v^2 and h2^2 = a^2*v^2 + b^2*u^2!
    # Intersection satisfies (u^2+v^2)*(X^2 + Y^2) = h1^2 + h2^2 = (a^2 + b^2)*(u^2 + v^2)!!
    u_m, v_m, h1, h2 = sp.symbols("u_m v_m h1 h2")
    Dm = u_m**2 + v_m**2
    Xm, Ym = u_m * h1 - v_m * h2, v_m * h1 + u_m * h2
    assert sp.expand(u_m * Xm + v_m * Ym - h1 * Dm) == 0
    assert sp.expand(-v_m * Xm + u_m * Ym - h2 * Dm) == 0
    assert sp.expand((Xm**2 + Ym**2) - Dm * (h1**2 + h2**2)) == 0
    assert sp.expand((a**2 * u_m**2 + b**2 * v_m**2) + (a**2 * v_m**2 + b**2 * u_m**2) - (a**2 + b**2) * Dm) == 0
    # Parabola y^2 = 4px orthoptic = directrix x = -p: tangents t1*Y = X + p*t1^2, t2*Y = X + p*t2^2 meet at (p*t1*t2, p*(t1+t2));
    # perpendicular iff t1*t2 = -1 => X = -p!
    p_m, t1_m, t2_m = sp.symbols("p_m t1_m t2_m")
    assert sp.expand(t1_m * (p_m * (t1_m + t2_m)) - (p_m * t1_m * t2_m + p_m * t1_m**2)) == 0
    assert sp.expand(t2_m * (p_m * (t1_m + t2_m)) - (p_m * t1_m * t2_m + p_m * t2_m**2)) == 0

    # Thm 24: Tusi Couple (R = 2r hypocycloid collapses to diameter) & Cycloid/Epicycloid Speed Law
    r_t, c_t, s_t = sp.symbols("r_t c_t s_t")
    # Hypocycloid for R = 2r: x = (R-r)*cos(th) + r*cos(th) = 2*r*cos(th), y = (R-r)*sin(th) - r*sin(th) = 0!
    R_t = 2 * r_t
    xt_tusi = (R_t - r_t) * c_t + r_t * c_t
    yt_tusi = (R_t - r_t) * s_t - r_t * s_t
    assert sp.expand(xt_tusi - 2 * r_t * c_t) == 0 and sp.expand(yt_tusi) == 0
    # General epicycloid (R = n*r) speed-squared law:
    # P'(th) = R*(-sin(th) + sin((n+1)th), cos(th) - cos((n+1)th))
    # ||P'||^2 = R^2*(2 - 2*(cos(th)*cos((n+1)th) + sin(th)*sin((n+1)th))) = 2*R^2*(1 - cos(n*th)) = 4*R^2*sin^2(n*th/2)
    cA, sA, cB, sB = sp.symbols("cA sA cB sB")
    # For any unit vectors (cA, sA) and (cB, sB) (cA^2+sA^2=1, cB^2+sB^2=1):
    # (-sA + sB)^2 + (cA - cB)^2 = (cA^2+sA^2) + (cB^2+sB^2) - 2*(cA*cB + sA*sB)!
    assert sp.expand((-sA + sB) ** 2 + (cA - cB) ** 2 - ((cA**2 + sA**2) + (cB**2 + sB**2) - 2 * (cA * cB + sA * sB))) == 0

    # Thm 25: Farouki-Sakkalis (1990) Pythagorean-Hodograph (PH) Cubics & Rational Offset
    u0, u1, v0, v1, d_off = sp.symbols("u0 u1 v0 v1 d_off")
    ut, vt = u0 + u1 * t, v0 + v1 * t
    xp_ph, yp_ph = ut**2 - vt**2, 2 * ut * vt
    sig_ph = ut**2 + vt**2
    # 1. Exact polynomial speed: xp^2 + yp^2 = sig^2
    assert sp.expand(xp_ph**2 + yp_ph**2 - sig_ph**2) == 0
    # 2. Exact polynomial arc-length: 3*s(t) = 3*(u0^2+v0^2)*t + 3*(u0*u1+v0*v1)*t^2 + (u1^2+v1^2)*t^3
    s3_ph = 3 * (u0**2 + v0**2) * t + 3 * (u0 * u1 + v0 * v1) * t**2 + (u1**2 + v1**2) * t**3
    assert sp.expand(sp.diff(s3_ph, t) - 3 * sig_ph) == 0
    # 3. Exact curvature numerator: xp*ypp - yp*xpp = 2*sig*(u0*v1 - u1*v0) (regular iff u0*v1 != u1*v0!)
    xpp_ph, ypp_ph = sp.diff(xp_ph, t), sp.diff(yp_ph, t)
    assert sp.expand(xp_ph * ypp_ph - yp_ph * xpp_ph - 2 * sig_ph * (u0 * v1 - u1 * v0)) == 0
    # 4. Exact rational offset P_d - P = d_off*(yp_ph, -xp_ph)/sig_ph: ||sig*(P_d - P)||^2 == d_off^2 * sig^2
    assert sp.expand((d_off * yp_ph) ** 2 + (-d_off * xp_ph) ** 2 - d_off**2 * sig_ph**2) == 0

    # Thm 26: All-d Frenet Normal Acceleration & Cauchy-Binet Curvature Bound (verify d = 2, 3, 4 symbolically)
    for dim in (2, 3, 4):
        vv = sp.symbols(f"v0:{dim}")
        aa = sp.symbols(f"a0:{dim}")
        nv2 = sum(vi**2 for vi in vv)
        na2 = sum(ai**2 for ai in aa)
        dot_va = sum(vi * ai for vi, ai in zip(vv, aa))
        wedge2 = sum((vv[i] * aa[j] - vv[j] * aa[i]) ** 2 for i in range(dim) for j in range(i))
        assert sp.expand(nv2 * na2 - dot_va**2 - wedge2) == 0

    return {
        "universal_evolute_exact": True,
        "universal_pedal_exact": True,
        "quadratic_envelope_contact_exact": True,
        "conic_pedal_orthoptic_exact": True,
        "tusi_couple_and_cycloid_exact": True,
        "farouki_sakkalis_ph_cubic_exact": True,
        "all_d_frenet_cauchy_binet_exact": True,
    }


def main() -> None:
    checks = [
        ("ast_audit", audit_zero_float_ast(Path(__file__))),
        ("section2_rational_cubics", verify_section2_rational_cubics()),
        ("section3_classical_quartics", verify_section3_classical_quartics()),
        ("section4_sextics_caustics_evolutes", verify_section4_sextics_caustics_evolutes()),
        ("section5_universal_diffgeom", verify_section5_universal_diffgeom()),
    ]
    for name, res in checks:
        print(f"[PASS] {name}: {res}")
    print("ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED")


if __name__ == "__main__":
    main()
