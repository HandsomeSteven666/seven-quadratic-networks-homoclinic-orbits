#!/usr/bin/env python3
"""Exact, reproducible algebra checks for the global homoclinic proof.

Run with Python 3 and SymPy:
    python verify_global_rotation.py

The default output is global_rotation_symbolic_verification.json beside this
script.  These checks use symbolic identities and exact rational numbers only.
They do not prove the analytic, topological, compactness, or external-theorem
steps of the manuscript.  In particular, checking a Melnikov prefactor does
not by itself establish the convergence or covariance of its integral.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
from datetime import datetime, timezone
from pathlib import Path

import sympy as sp


CHECKS: list[dict[str, object]] = []


def reduced(expression: sp.Expr) -> sp.Expr:
    # Rational cancellation before heuristic simplification avoids a very
    # expensive expansion of the logarithmic moving-coordinate identity.
    candidate = sp.cancel(sp.together(expression))
    if candidate == 0:
        return candidate
    return sp.factor(sp.simplify(candidate))


def check(name: str, residual: object, category: str, note: str = "") -> None:
    if isinstance(residual, sp.MatrixBase):
        entries = list(residual)
    elif isinstance(residual, (list, tuple)):
        entries = list(residual)
    else:
        entries = [residual]
    result = [reduced(sp.sympify(entry)) for entry in entries]
    passed = all(entry == 0 for entry in result)
    CHECKS.append(
        {
            "name": name,
            "category": category,
            "passed": passed,
            "residuals": [str(entry) for entry in result],
            "note": note,
        }
    )
    if len(CHECKS) % 10 == 0:
        print(f"Checked {len(CHECKS)} exact identities...", flush=True)


def det(first: sp.Matrix, second: sp.Matrix) -> sp.Expr:
    return sp.det(sp.Matrix.hstack(first, second))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    X, Y, A, alpha, beta = sp.symbols("X Y A alpha beta", positive=True)
    q, eps, h, theta = sp.symbols("q eps h theta", positive=True)
    xi, ell, Z = sp.symbols("xi ell Z", real=True)
    r, s, c, k1, k2, k3, k4 = sp.symbols(
        "r s c k1 k2 k3 k4", positive=True
    )
    a0, B0 = sp.symbols("a0 B0", positive=True)
    delta = beta - alpha
    D = 2 * q - 1
    C = D + eps
    coords = sp.Matrix([X, Y])

    # Physical mass action, normalization, and inverse parameter maps.
    xp = k3 * X / (r * k2)
    yp = k3 * Y / (s * k4)
    physical = sp.Matrix(
        [k1 * xp**2 - k2 * xp * yp + c * k4 * yp**2,
         r * k2 * xp * yp - k3 * yp - s * k4 * yp**2]
    )
    normalized = sp.diag(r * k2 / k3**2, s * k4 / k3**2) * physical
    expected_normal = sp.Matrix(
        [k1 / (r * k2) * X**2 - k2 / (s * k4) * X * Y
         + (r * c / s) * k2 / (s * k4) * Y**2,
         Y * (X - Y - 1)]
    )
    check("physical normalization, both equations", normalized - expected_normal,
          "physical parameters")
    check("inverse realization of arbitrary normalized parameters",
          [r * a0 / r - a0, 1 / (s * (1 / (s * B0))) - B0],
          "physical parameters")
    networks = [(2, 2, 0), (2, 3, 0), (2, 2, 1),
                (3, 1, 0), (3, 2, 0), (3, 3, 0), (3, 2, 1)]
    q_expected = [1, sp.Rational(3, 2), 2, 1, 2, 3, 4]
    check("seven network values of q",
          [sp.Rational((b - 1) * cc, 2 - dd) - qq
           for (b, cc, dd), qq in zip(networks, q_expected)],
          "physical parameters")
    completion = a0 * (X - B0 * Y / (2 * a0))**2 \
        + B0 * (q - B0 / (4 * a0)) * Y**2
    check("nonnegative-square decomposition outside the two-equilibrium region",
          a0 * X**2 - B0 * X * Y + q * B0 * Y**2 - completion,
          "physical parameters",
          "The inequality requires B0 <= 4*q*a0; the script checks the identity.")

    alpha_e = 2 * q / (1 + eps)
    beta_e = 2 * q / (1 - eps)
    delta_e = 4 * q * eps / (1 - eps**2)
    a_e = h * (1 - eps**2) / (4 * q * eps)
    B_e = h / eps
    check("shape parameter factorization of the first equation",
          a_e * (X - alpha_e * Y) * (X - beta_e * Y)
          - (a_e * X**2 - B_e * X * Y + q * B_e * Y**2),
          "parameter coordinates")
    check("slope and scale coordinate identities",
          [beta_e - alpha_e - delta_e,
           alpha_e * beta_e / (alpha_e + beta_e) - q,
           a_e * delta_e - h,
           1 - 4 * q * a_e / B_e - eps**2],
          "parameter coordinates")
    q_ab = alpha * beta / (alpha + beta)
    eps_ab = delta / (alpha + beta)
    check("D-epsilon is positive throughout the slope domain",
          2 * q_ab - 1 - eps_ab - 2 * beta * (alpha - 1) / (alpha + beta),
          "parameter coordinates",
          "The displayed factor is positive when 1 < alpha < beta.")
    check("chemical q restriction equals the product restriction",
          (alpha - 1) * (beta - 1) - 1
          - (alpha + beta) * (q_ab - 1),
          "parameter coordinates")
    physical_radicand = 1 - 4 * (r * c / s) * (k1 / (r * k2)) / (k2 / (s * k4))
    check("physical shape radicand",
          physical_radicand - (1 - 4 * c * k1 * k4 / k2**2),
          "physical parameters")
    check("physical scale squared",
          (k2 / (s * k4))**2 * physical_radicand
          - (k2**2 - 4 * c * k1 * k4) / (s**2 * k4**2),
          "physical parameters",
          "Positive square roots give the stated h formula.")
    rate1 = r * k2 * h * (1 - eps**2) / (4 * q * eps)
    rate4 = k2 * eps / (s * h)
    check("all-rate inverse map recovers a and B",
          [rate1 / (r * k2) - a_e, k2 / (s * rate4) - B_e],
          "physical parameters")
    check("all-rate inverse map recovers the physical discriminant",
          (k2**2 - 4 * (q * s / r) * rate1 * rate4) / k2**2 - eps**2,
          "physical parameters")

    # Algebra used by the existing global phase-plane argument.
    f = A * (X - alpha * Y) * (X - beta * Y)
    g0 = Y * (X - Y - 1)
    F = sp.Matrix([f, g0])
    JF = F.jacobian(coords)
    divF = sp.trace(JF)
    S = {X: alpha / (alpha - 1), Y: 1 / (alpha - 1)}
    E = {X: beta / (beta - 1), Y: 1 / (beta - 1)}
    check("both positive equilibria", list(F.subs(S)) + list(F.subs(E)),
          "global phase plane")
    JS, JE = JF.subs(S), JF.subs(E)
    check("saddle and nonsaddle trace and determinant",
          [sp.trace(JS) + (A * delta + 1) / (alpha - 1),
           JS.det() + A * delta / (alpha - 1),
           sp.trace(JE) - (A * delta - 1) / (beta - 1),
           JE.det() - A * delta / (beta - 1)],
          "global phase plane")
    eigdisc = (h - 1)**2 - 4 * h * (beta - 1)
    hm = (sp.sqrt(beta) - sp.sqrt(beta - 1))**2
    hn = (sp.sqrt(beta) + sp.sqrt(beta - 1))**2
    check("focus-to-node thresholds", eigdisc - (h - hm) * (h - hn),
          "global phase plane")
    rho_s = sp.symbols("rho_s")
    eigen_residual = det(sp.Matrix([rho_s, 1]), JS * sp.Matrix([rho_s, 1]))
    check("unstable eigendirection polynomial",
          eigen_residual
          - (rho_s * (rho_s - 1) - A * delta * (alpha - rho_s)) / (alpha - 1),
          "global phase plane")
    dulac_log_gradient = sp.Matrix([-2 * beta / (delta * X), -1 / Y])
    dulac = divF + dulac_log_gradient.dot(F)
    check("fixed Dulac multiplier identity",
          dulac - (-2 * A * alpha / delta * (X - beta * Y)**2 / X
                   + (A * delta - 1) * Y),
          "global phase plane")
    Ysecond = (sp.Matrix([sp.diff(g0, X), sp.diff(g0, Y)]).dot(F)).subs(X, 1 + Y)
    check("Y-extremum identity", Ysecond
          - A * Y * (1 - (alpha - 1) * Y) * (1 - (beta - 1) * Y),
          "global phase plane")
    zz = sp.symbols("zz")
    zdot = ((Y * f - X * g0) / Y**2).subs(X, zz * Y)
    check("projective slope equation used for boundary avoidance",
          zdot - (zz + Y * (A * (zz - alpha) * (zz - beta) - zz * (zz - 1))),
          "global phase plane")
    check("normal components on the three region boundaries",
          [(f - alpha * g0).subs(X, alpha * Y)
           + alpha * Y * ((alpha - 1) * Y - 1),
           (f - beta * g0).subs(X, beta * Y)
           + beta * Y * ((beta - 1) * Y - 1),
           (f - g0).subs(X, 1 + Y) - f.subs(X, 1 + Y)],
          "global phase plane",
          "Directional inequalities and finite hitting still require the phase-plane proof.")

    u, vv = sp.symbols("u vv", real=True)
    R = beta - 1
    substitution = {X: beta / R + u - sp.sqrt(R) * vv, Y: 1 / R + u, A: 1 / delta}
    fu = g0.subs(substitution, simultaneous=True)
    fv = (-(f - g0) / sp.sqrt(R)).subs(substitution, simultaneous=True)
    P2 = -sp.sqrt(R) * u * vv
    Q2 = -sp.sqrt(R) / delta * ((alpha - 1) * u**2 + 2 * sp.sqrt(R) * u * vv + vv**2)
    check("Hopf coordinate equations", [fu + vv / sp.sqrt(R) - P2,
                                       fv - u / sp.sqrt(R) - Q2],
          "global phase plane")
    Puu, Puv, Pvv = sp.diff(P2, u, 2), sp.diff(P2, u, vv), sp.diff(P2, vv, 2)
    Quu, Quv, Qvv = sp.diff(Q2, u, 2), sp.diff(Q2, u, vv), sp.diff(Q2, vv, 2)
    l1 = (Puv * (Puu + Pvv) - Quv * (Quu + Qvv) - Puu * Quu + Pvv * Qvv) * sp.sqrt(R) / 16
    check("supercritical first Lyapunov coefficient",
          l1 + alpha * (beta - 1)**2 / (4 * delta**2),
          "global phase plane")

    # Direct first transformation, starting again from the quadratic field.
    ah = h * (1 - eps**2) / (4 * q * eps)
    Fh = sp.Matrix([ah * X**2 - h / eps * X * Y + q * h / eps * Y**2,
                    Y * (X - Y - 1)])
    xi_xy = (1 - 2 * q * Y / X) / eps
    v_xy = 2 * q / (h * X)
    Phi1 = sp.Matrix([xi_xy, v_xy])
    J1 = Phi1.jacobian(coords)
    speed1 = h * Y / eps
    Ft = theta * (D + eps * xi) - eps * (xi**2 - 1) / 2
    gg = eps**2 * (xi**2 - 1) / (2 * (1 - eps * xi))
    Gause = sp.Matrix([v_xy - Ft.subs({theta: 1 / h, xi: xi_xy}),
                       -gg.subs(xi, xi_xy) * v_xy])
    check("quadratic field to Gause field, both equations",
          J1 * Fh / speed1 - Gause, "Gause transformation")
    check("first coordinate Jacobian determinant",
          J1.det() + 4 * q**2 / (eps * h * X**3),
          "Gause transformation")
    check("first positive time factor in both notations",
          speed1 - h * (1 - eps * xi_xy) * X / (2 * q * eps),
          "Gause transformation")
    ell_xy = sp.log(2 * q / (C * X))
    Phi_log = sp.Matrix([xi_xy, ell_xy])
    Jlog = Phi_log.jacobian(coords)
    check("centered logarithm is independent of the scale parameter",
          v_xy / ((1 / h) * C) - 2 * q / (C * X),
          "Gause transformation")
    check("logarithmic coordinate Jacobian determinant",
          Jlog.det() + 2 * q / (eps * X**2),
          "Gause transformation")
    H = theta * C * (sp.exp(ell) - 1)
    L = eps * (xi - 1) * (theta - (xi + 1) / 2)
    check("centered first component",
          theta * C * sp.exp(ell) - Ft - (H - L),
          "Gause transformation")
    check("centered logarithmic second component",
          (sp.Matrix([sp.diff(ell_xy, X), sp.diff(ell_xy, Y)]).dot(Fh)) / speed1
          + gg.subs(xi, xi_xy), "Gause transformation")

    # Analytic energy coordinate and fixed-Z parameter derivative.
    K = sp.exp(ell) - ell - 1
    energy = 2 * theta * C * K
    check("energy derivative gives Z_ell = H/Z",
          sp.diff(energy, ell) - 2 * H, "energy transformation")
    check("energy parameter derivative gives Z_theta = Z/(2 theta)",
          sp.diff(energy, theta) - energy / theta, "energy transformation")
    check("energy coordinate has nonzero derivative at the origin",
          sp.limit(energy / ell**2, ell, 0) - theta * C,
          "energy transformation",
          "The increasing branch has derivative sqrt(theta*C)>0.")
    aa, lam = sp.symbols("aa lam", positive=True)
    Pnew = Z - aa * L
    check("second positive time change and first component",
          (Z / H) * (H - L) - Pnew.subs(aa, Z / H),
          "energy transformation")
    check("second positive time change and second component",
          ((H / Z) * (-gg)) / (H / Z) + gg,
          "energy transformation")
    Jtotal = -2 * q / (eps * X**2 * aa)
    speed_total = h * Y / (eps * aa)
    check("total Jacobian equals the product of coordinate Jacobians",
          Jtotal - Jlog.det() / aa, "energy transformation")
    check("total positive time factor equals the product of time factors",
          speed_total - speed1 / aa, "energy transformation")
    check("Jacobian-to-time ratio",
          Jtotal / speed_total + 2 * q / (h * X**2 * Y),
          "energy transformation")
    ell_theta = -K / (theta * (sp.exp(ell) - 1))
    H_theta_fixed_Z = sp.diff(H, theta) + sp.diff(H, ell) * ell_theta
    lambda_exact = (1 + sp.exp(ell) * (ell - 1)) / (theta * (sp.exp(ell) - 1)**2)
    check("fixed-energy lambda identity",
          H_theta_fixed_Z / H - lambda_exact, "rotation sign")
    check("lambda continuation at the origin",
          sp.limit(theta * lambda_exact, ell, 0) - sp.Rational(1, 2),
          "rotation sign")
    numerator = 1 + sp.exp(ell) * (ell - 1)
    denominator = (sp.exp(ell) - 1)**2
    check("lambda numerator derivative for its strict positivity proof",
          sp.diff(numerator, ell) - ell * sp.exp(ell), "rotation sign")
    check("lambda upper-bound convexity certificate",
          denominator - numerator - sp.exp(ell) * (sp.exp(ell) - 1 - ell),
          "rotation sign")
    Ptheta = -aa * sp.diff(L, theta) + aa * lam * L
    bracket = 1 - theta * lam + lam * (xi + 1) / 2
    expected_Ptheta = -eps * aa * (xi - 1) * bracket
    check("parameter derivative at fixed energy coordinate",
          Ptheta - expected_Ptheta, "rotation sign")
    determinant_new = det(sp.Matrix([Pnew, -gg]), sp.Matrix([Ptheta, 0]))
    check("rotation determinant sign factorization",
          determinant_new + eps**3 * aa * (xi + 1) * (xi - 1)**2
          * bracket / (2 * (1 - eps * xi)),
          "rotation sign",
          "On -1<xi<1/eps, the factored expression is strictly negative except at xi=1.")
    rr = sp.symbols("rr")
    check("positive bracket written using 0<theta*lambda<1",
          bracket.subs(lam, rr / theta)
          - ((1 - rr) + rr * (xi + 1) / (2 * theta)),
          "rotation sign")

    # Divergence, adjoint weights, coboundaries, and Melnikov prefactors.
    divh = sp.trace(Fh.jacobian(coords))
    log_jac_gradient = sp.Matrix([-2 / X, 0])
    log_speed_gradient = sp.Matrix([0, 1 / Y])
    expected_div_log = eps * (xi_xy - 1 / h)
    check("divergence covariance for the first coordinate/time transformation",
          (divh + (log_jac_gradient - log_speed_gradient).dot(Fh)) / speed1
          - expected_div_log, "Melnikov covariance")
    check("energy-stage divergence covariance",
          sp.diff(Pnew, xi) - aa * eps * (xi - theta),
          "Melnikov covariance")
    tt = sp.symbols("tt", real=True)
    weight = sp.Function("weight")(tt)
    jac = sp.Function("jac")(tt)
    speed = sp.Function("speed")(tt)
    div = sp.Function("div")(tt)
    jac0, speed0 = sp.symbols("jac0 speed0", nonzero=True)
    pulled_weight = weight * jac0 * speed / (jac * speed0)
    pulled_div = (div + sp.diff(jac, tt) / jac - sp.diff(speed, tt) / speed) / speed
    weight_residual = sp.diff(pulled_weight, tt) / speed + pulled_div * pulled_weight
    check("adjoint weight covariance differential identity",
          weight_residual.subs(sp.diff(weight, tt), -div * weight),
          "Melnikov covariance",
          "The integral normalization is weight(0)=1 on both sections.")

    psi = g0**2 / (2 * Y)
    Lpsi = sp.Matrix([sp.diff(psi, X), sp.diff(psi, Y)]).dot(F) - divF * psi
    cA = (alpha + beta - 1 / A) / 2
    I_integrand = (X / Y - cA) * g0**2
    check("old indefinite integral coboundary identity",
          Lpsi - (f * g0 - A * I_integrand), "Melnikov covariance")

    ff1 = sp.Function("ff1")(X, Y)
    ff2 = sp.Function("ff2")(X, Y)
    ww1 = sp.Function("ww1")(X, Y)
    ww2 = sp.Function("ww2")(X, Y)
    FF = sp.Matrix([ff1, ff2])
    WW = sp.Matrix([ww1, ww2])
    chi = det(FF, WW)
    lie = WW.jacobian(coords) * FF - FF.jacobian(coords) * WW
    Lchi = sp.Matrix([sp.diff(chi, X), sp.diff(chi, Y)]).dot(FF) \
        - sp.trace(FF.jacobian(coords)) * chi
    check("general moving-coordinate Lie-bracket coboundary identity",
          det(FF, lie) - Lchi, "Melnikov covariance",
          "Validity of the integrated endpoint cancellation is proved analytically in the manuscript.")

    # Check parameter covariance pointwise in the two actual stages.
    # Factoring the composition avoids expanding nested logarithms in X,Y.
    F_theta_original = Fh.subs(h, 1 / theta)
    original_theta_determinant = det(F_theta_original, F_theta_original.diff(theta))
    centered = sp.Matrix([H - L, -gg])
    centered_theta_determinant = det(centered, centered.diff(theta))
    exp_ell_xy = 2 * q / (C * X)
    centered_theta_xy = centered_theta_determinant.subs(
        {xi: xi_xy, sp.exp(ell): exp_ell_xy}, simultaneous=True
    )
    check("first-stage parameter covariance, pointwise",
          centered_theta_xy - Jlog.det() / (Y / (theta * eps))**2
          * original_theta_determinant,
          "Melnikov covariance",
          "The map (X,Y)->(xi,ell) is parameter independent; its time derivative contributes a vector parallel to the field.")
    energy_coords = sp.Matrix([xi, ell])
    W_theta = sp.Matrix([0, K / (theta * (sp.exp(ell) - 1))])
    chi_theta = det(centered, W_theta)
    Lchi_theta = sp.Matrix([sp.diff(chi_theta, xi), sp.diff(chi_theta, ell)]).dot(centered) \
        - sp.trace(centered.jacobian(energy_coords)) * chi_theta
    new_determinant_over_aa = (-eps * gg * (xi - 1) * bracket).subs(lam, lambda_exact)
    check("actual energy-coordinate parameter covariance, pointwise",
          new_determinant_over_aa - centered_theta_determinant - Lchi_theta,
          "Melnikov covariance",
          "W_theta=(D Phi_theta)^(-1) partial_theta Phi_theta; the Lie-bracket term has the checked weighted coboundary form.")

    X0, Y0, f0 = sp.symbols("X0 Y0 f0", positive=True)
    ratio0 = -2 * q * theta / (X0**2 * Y0)
    theta_A = -theta / A
    check("Melnikov parameter/coordinate covariance prefactor",
          theta_A / ratio0 - X0**2 * Y0 / (2 * q * A),
          "Melnikov covariance")
    check("old I is minus the original A-Melnikov integral",
          det(F, F.diff(A)) + f * g0 / A,
          "Melnikov covariance",
          "Combining this identity with the checked coboundary gives M_F,A=-I.")
    check("signed old-I to new-Melnikov prefactor",
          -(theta_A / ratio0) + X0**2 * Y0 / (2 * q * A),
          "Melnikov covariance")
    check("shooting h-derivative prefactor",
          (theta_A / ratio0) / (delta * f0)
          - X0**2 * Y0 / (2 * q * (A * delta) * f0),
          "Melnikov covariance",
          "At the section, f0>0; hence Delta_h and M_G,theta have the same negative sign.")

    script = Path(__file__).resolve()
    output = args.output or script.with_name("global_rotation_symbolic_verification.json")
    failed = [item["name"] for item in CHECKS if not item["passed"]]
    report = {
        "title": "Exact symbolic verification of the global rotation proof",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": platform.python_version(),
        "sympy_version": sp.__version__,
        "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "total_checks": len(CHECKS),
        "passed_checks": len(CHECKS) - len(failed),
        "failed_checks": failed,
        "all_passed": not failed,
        "method": "Exact SymPy algebra and exact limits; no floating-point orbit integrations or numerical parameter scans.",
        "assumptions": [
            "All physical rates and normalization scales are strictly positive.",
            "1 < alpha < beta; equivalently 0 < epsilon < 1 and D > epsilon in shape coordinates.",
            "For the seven networks q is one of 1, 3/2, 2, 3, 4.",
            "The rotation strip is -1 < xi < 1/epsilon; theta>0 and a_theta(Z)>0.",
            "All removable expressions at ell=Z=0 use their real analytic continuations.",
        ],
        "scope": {
            "established_by_checks": "The stated algebraic identities, coordinate/time factors, exact local coefficient, and covariance prefactors have zero symbolic residuals when all checks pass.",
            "not_established_by_checks": "This script is not a formal proof of the full theorem. It does not prove global existence, finite first hits, compactness, Jordan-curve arguments, convergence of improper integrals, endpoint cancellations, applicability of external theorems, or absence of further homoclinic roots. Those are analytic and topological arguments in the manuscript and its independent audit.",
        },
        "checks": CHECKS,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"{len(CHECKS) - len(failed)}/{len(CHECKS)} exact checks passed.")
    print(f"Report: {output}")
    if failed:
        for name in failed:
            print(f"FAILED: {name}")
    print("Symbolic checks are not a formal verification of the complete theorem.")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
