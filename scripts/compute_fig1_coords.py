"""Strictly isolated 35-digit mpmath Figure 1 coordinate generator for:
Exact Classical Algebraic Curves, Rational Parametrizations, Evolutes, Pedals, and Envelopes.

Outputs verbatim TikZ/pgfplots coordinate lists for:
  Panel A: Steiner Deltoid (a=1) with its inscribed unit circle X^2+Y^2=1,
           showing an exact Steiner tangent-chord of constant length 4a=4 (midpoint on circle)
           together with the 4-cusped Astroid (a=3) sharing cusp (3,0) with the Deltoid.
  Panel B: Limaçon of Pascal morphological transition r(theta) = b + cos(theta) (a=1):
           inner loop (b=0.5), Cardioid cusp (b=1.0), dimpled (b=1.5), and flat-dimple convex
           boundary (b=2.0), illustrating Theorem 10's exact (b-a) and (b-2a) curvature zeros.
"""
from __future__ import annotations

import mpmath as mp

mp.mp.dps = 35


def fmt(val: mp.mpf, digits: int = 5) -> str:
    if abs(val) < mp.mpf("1e-25"):
        return "0.0"
    return mp.nstr(val, digits)


def main() -> None:
    print("=== PANEL A: STEINER DELTOID (a=1) + INSCRIBED CIRCLE + 4-CUSPED ASTROID (a=3) ===")
    # Deltoid (a=1): x = 2*cos(th) + cos(2*th), y = 2*sin(th) - sin(2*th), 49 points on [0, 2*pi]
    delt_pts = []
    circ_pts = []
    for k in range(49):
        th = 2 * mp.pi * k / 48
        xd = 2 * mp.cos(th) + mp.cos(2 * th)
        yd = 2 * mp.sin(th) - mp.sin(2 * th)
        delt_pts.append(f"({fmt(xd)},{fmt(yd)})")
        circ_pts.append(f"({fmt(mp.cos(th))},{fmt(mp.sin(th))})")
    print("deltoid_a1:", " ".join(delt_pts))
    print("inscribed_circle:", " ".join(circ_pts))
    # Exact Steiner tangent chord at alpha = pi/6 (phi=2*alpha=pi/3, Q1=-pi/6, Q2=5*pi/6):
    # Chord length = 4.00000 exactly, midpoint = (cos(pi/3), sin(pi/3)) = (0.5, 0.86603) on unit circle!
    alpha = mp.pi / 6
    phi_t, phi_1, phi_2 = 2 * alpha, -alpha, mp.pi - alpha
    chord_pts = []
    for ph in (phi_1, phi_t, phi_2):
        chord_pts.append(f"({fmt(2*mp.cos(ph)+mp.cos(2*ph))},{fmt(2*mp.sin(ph)-mp.sin(2*ph))})")
    print("steiner_chord_pi6:", " ".join(chord_pts))
    # Also Astroid (a=3) enclosing deltoid? No, plot scaled Astroid (a=3) vs Deltoid (a=1) -> both touch (-3,0)/(3,0)!
    # Wait: Deltoid cusps at (3,0), (-1.5, +-2.598); Astroid (a=3) cusps at (+-3, 0), (0, +-3) -> super clean contrast!
    ast_pts = []
    for k in range(49):
        th = 2 * mp.pi * k / 48
        ast_pts.append(f"({fmt(3 * mp.cos(th)**3)},{fmt(3 * mp.sin(th)**3)})")
    print("astroid_a3:", " ".join(ast_pts))

    print("\n=== PANEL B: LIMACON OF PASCAL MORPHOLOGY r(theta) = b + cos(theta) (a=1) ===")
    # 49 points for b = 0.5 (inner loop), 1.0 (cardioid cusp), 1.5 (dimpled), 2.0 (convex boundary)
    for label, b_val in [("limacon_b05", mp.mpf("0.5")), ("cardioid_b10", mp.mpf("1.0")),
                         ("limacon_b15", mp.mpf("1.5")), ("limacon_b20", mp.mpf("2.0"))]:
        pts = []
        for k in range(49):
            th = 2 * mp.pi * k / 48
            r = b_val + mp.cos(th)
            pts.append(f"({fmt(r * mp.cos(th))},{fmt(r * mp.sin(th))})")
        print(f"{label}:", " ".join(pts))


if __name__ == "__main__":
    main()
