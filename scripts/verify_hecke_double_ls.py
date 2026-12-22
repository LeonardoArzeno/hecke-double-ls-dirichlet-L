#!/usr/bin/env python3
"""
Independent verification suite for:
  "Hecke-Separated Double Spectral Large Sieve for Prime-Twisted Kloosterman
   Fractions and the Twisted Second Moment of Dirichlet L-Functions up to q^{1081/2112}"

Checks:
  1. Exact rational exponent arithmetic (1081/2112, 17/33, 25/352, 1/11, 25/768).
  2. Exact LP dominance over all non-generic divisor blocks (G0, G1, G2, D, D0)
     for Theorem 1.1 (bounded beta, Hecke pull-out at prime p0 = q).
  3. Exact LP verification over ALL 12 sub-polytopes of the 4D BPRZ region A_3
     for every error term (t1, t1b, t2, t4, t4b, reg, exc), plus A_kl <= l,
     30 N L / M < q, 2 M_1 < q, and Stratum II/III dominance, both unconditionally
     (theta = 7/64, kappa = 1081/2112) and under Ramanujan (theta = 0, kappa = 17/33).
  4. Numerical verification of the stationary-phase L^1 Mellin bound
     int |hat{f}(i xi)| dxi <= C (1 + phi_0)^{1/2} for phi_0 in {1, 10, 50, 200}.
"""

from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

print("=" * 78)
print("1. EXACT RATIONAL EXPONENT VERIFICATION")
print("=" * 78)

th_KS = Fraction(7, 64)
delta_KS = (1 - 2 * th_KS) / 66
kappa_KS = Fraction(1, 2) + delta_KS
l_KS = 6 * delta_KS
sav0_KS = (Fraction(1, 8) - th_KS / 4) / 3

assert delta_KS == Fraction(25, 2112), delta_KS
assert kappa_KS == Fraction(1081, 2112), kappa_KS
assert l_KS == Fraction(25, 352), l_KS
assert sav0_KS == Fraction(25, 768), sav0_KS
assert kappa_KS > Fraction(51, 101)
assert kappa_KS > Fraction(27, 53)

# Ramanujan / Selberg (theta = 0)
delta_R = Fraction(1, 66)
kappa_R = Fraction(1, 2) + delta_R
l_R = 6 * delta_R
sav0_R = Fraction(1, 24)
assert kappa_R == Fraction(17, 33)
assert l_R == Fraction(1, 11)

print(f"  [PASS] Unconditional (th=7/64): kappa < {kappa_KS} = {float(kappa_KS):.6f}, L = q^{l_KS}")
print(f"         Breach past 1/2: {delta_KS} = {float(delta_KS):.6f} vs BPRZ 1/202 = {1/202:.6f} ({float(delta_KS*202):.2f}x)")
print(f"         Saving at kappa=1/2: q^{sav0_KS} = q^{float(sav0_KS):.6f} vs BC18 q^{1/40:.6f}")
print(f"  [PASS] Ramanujan (th=0):        kappa < {kappa_R} = {float(kappa_R):.6f}, L = q^{l_R}")

print("\n" + "=" * 78)
print("2. EXACT LP DOMINANCE OVER NON-GENERIC DIVISOR BLOCKS (G0, G1, G2, D, D0)")
print("=" * 78)

# Polytope: g0 + g1 + d <= u, g2 <= u, 0 <= d0 <= d, g0, g1, g2 >= 0 (normalized u = 1)
A_blk = [
    [1, 1, 0, 1, 0],   # g0 + g1 + d <= 1
    [0, 0, 1, 0, 0],   # g2 <= 1
    [0, 0, 0, -1, 1],  # d0 <= d
]
b_blk = [1.0, 1.0, 0.0]
bnds_blk = [(0, None)] * 5

for label, th_f in [("th=7/64", float(th_KS)), ("th=0", 0.0)]:
    # Theorem 1.1 (bounded beta): F_reg = G0 G1^{1/2} G2^{-1/2} D^2 D0^{-1}
    c_reg = np.array([1.0, 0.5, -0.5, 2.0, -1.0])
    # B_exc ratio (1/p0) * N^2 D0^2 / (G0^4 G1^3 G2 D^4 L^4)
    c_exc = c_reg + th_f * np.array([-4.0, -3.0, -1.0, -4.0, 2.0])
    r_reg = -linprog(-c_reg, A_ub=A_blk, b_ub=b_blk, bounds=bnds_blk, method="highs").fun
    r_exc = -linprog(-c_exc, A_ub=A_blk, b_ub=b_blk, bounds=bnds_blk, method="highs").fun
    assert abs(r_reg - 2.0) < 1e-9
    assert abs(r_exc - (2.0 - 4.0 * th_f)) < 1e-9
    print(f"  [PASS] Block LP ({label}): max F_reg = {r_reg:.6f} (<=2), max F_exc = {r_exc:.6f} (<={2-4*th_f:.6f})")

print("\n" + "=" * 78)
print("3. EXACT LP VERIFICATION OVER ALL 12 SUB-POLYTOPES OF BPRZ REGION A_3")
print("=" * 78)

def verify_bprz_A3_LP(kappa_f, th_f, l_f, label):
    kappa = float(kappa_f)
    th = float(th_f)
    l = float(l_f)
    base_A = [
        [ 1,  0,  0,  0],
        [ 0,  1,  0,  0],
        [ 0,  0,  0,  1],
        [ 0,  0,  1, -1],
        [ 0,  0,  1,  1],
        [-1, -1, -1, -1],
    ]
    base_b = [kappa, kappa, kappa, 0.0, 1.0, -2.0]
    bounds = [(0, kappa)] * 4

    faces = [
        ("F1(b+m>=1)", [0, -1, -1, 0], -1.0),
        ("F2(a>=n)",   [-1, 0,  0, 1],  0.0),
        ("F3(m>=b)",   [0,  1, -1, 0],  0.0),
    ]
    subcases = [
        ("AM<=BN, a<=b", [[ 1, -1,  1, -1], [ 1, -1, 0, 0]], [0.0, 0.0], False, False),
        ("AM<=BN, a>=b", [[ 1, -1,  1, -1], [-1,  1, 0, 0]], [0.0, 0.0], False, True),
        ("AM>=BN, a<=b", [[-1,  1, -1,  1], [ 1, -1, 0, 0]], [0.0, 0.0], True,  False),
        ("AM>=BN, a>=b", [[-1,  1, -1,  1], [-1,  1, 0, 0]], [0.0, 0.0], True,  True),
    ]

    max_term = {t: -10.0 for t in ["t1", "d4", "t1b", "t2", "t4", "t4b", "reg", "exc"]}
    max_Akl = -10.0
    max_M1 = -10.0
    max_C = -10.0
    max_str2 = -10.0
    feasible_count = 0

    for fname, fA, fb in faces:
        for sname, sA, sb, swap_AMBN, a_ge_b in subcases:
            A_ub = base_A + [fA] + sA
            b_ub = base_b + [fb] + sb
            eM  = np.array([0,1,0,0] if swap_AMBN else [1,0,0,0], dtype=float)
            eN  = np.array([1,0,0,0] if swap_AMBN else [0,1,0,0], dtype=float)
            emm = np.array([0,0,0,1] if swap_AMBN else [0,0,1,0], dtype=float)
            enn = np.array([0,0,1,0] if swap_AMBN else [0,0,0,1], dtype=float)
            M_ge_N = (not a_ge_b) if swap_AMBN else a_ge_b
            emx = eM if M_ge_N else eN

            A_ub2 = A_ub + [(-eN - enn).tolist(), (-eN + emm).tolist()]
            b_ub2 = b_ub + [-1.0, 0.0]
            if not linprog([0,0,0,0], A_ub=A_ub2, b_ub=b_ub2, bounds=bounds, method="highs").success:
                continue
            feasible_count += 1

            vA   = 2*eN + enn - emm;              cA   = -1.0
            vTr  = 0.5*(eM + 3*eN - emm + enn);   cTr  = -1.0
            vPhi = eN + enn - eM - emm;           cPhi = 0.0

            # Auxiliary side conditions:
            # (1) A_kl <= l
            r = linprog(-vA, A_ub=A_ub2, b_ub=b_ub2, bounds=bounds, method="highs")
            max_Akl = max(max_Akl, -r.fun + cA)
            # (2) 30 N L / M < q: log_q(N L / M) = (eN - eM) + l < 1
            r = linprog(-(eN - eM), A_ub=A_ub2, b_ub=b_ub2, bounds=bounds, method="highs")
            max_C = max(max_C, -r.fun + l)
            # (3) 2 M_1 < q: M_1 <= 30 A_kl (N/M) L^4 -> vA + eN - eM + cA + 4*l < 1
            r = linprog(-(vA + eN - eM), A_ub=A_ub2, b_ub=b_ub2, bounds=bounds, method="highs")
            max_M1 = max(max_M1, -r.fun + cA + 4*l)
            # (4) Stratum II ratio to Stratum I: (N/M)^{1/2} L^{th - 1/2} <= 1
            r = linprog(-0.5*(eN - eM), A_ub=A_ub2, b_ub=b_ub2, bounds=bounds, method="highs")
            max_str2 = max(max_str2, -r.fun + (th - 0.5)*l)

            terms = [
                ("t1",  vTr + 0.5*(emx - eN - vA),                cTr - 0.5*cA - 0.5*l),
                ("d4",  vTr + 0.25*vPhi - 0.5*vA,                 cTr + 0.25*cPhi - 0.5*cA - 0.5*l),
                ("t1b", vTr + 0.5*(emx + vA - 2*eN),              cTr + 0.5*cA - 0.5*l),
                ("t2",  vTr + 0.5*(emx - eM - 0.5*eN),            cTr - 0.25*l),
                ("t4",  vTr + 0.25*vPhi - 0.25*(eN + vA),         cTr + 0.25*cPhi - 0.25*cA - 0.25*l),
                ("t4b", vTr + 0.25*vPhi - 0.25*eN,                cTr + 0.25*cPhi - 0.5*l),
                ("reg", vTr + 0.25*eN - 0.5*eM - 0.5*vA + 0.375*vPhi, cTr - 0.5*cA + l + 0.25*th),
                ("exc", vTr + 0.25*eN - 0.5*eM - 0.5*vA + 0.375*vPhi + 0.25*th*(4*eM - 2*eN),
                        cTr - 0.5*cA + l + 0.25*th + 0.25*th*(-1.0 - 8*l)),
            ]
            for tname, v, c in terms:
                res = linprog(-v, A_ub=A_ub2, b_ub=b_ub2, bounds=bounds, method="highs")
                max_term[tname] = max(max_term[tname], -res.fun + c)

    assert max_Akl <= l + 1e-9, f"max_Akl={max_Akl} > l={l}"
    assert max_C < 0.20, f"max_C={max_C}"
    assert max_M1 < 0.50, f"max_M1={max_M1}"
    assert max_str2 < 0.0, f"max_str2={max_str2}"
    for tname, val in max_term.items():
        assert val <= 1e-9, f"{label}: term {tname} = {val} > 0"
    print(f"  [PASS] {label} ({feasible_count} feasible sub-polytopes):")
    print(f"         max(A_kl)={max_Akl:.6f} <= l={l:.6f} | max(log_q(NL/M))={max_C:.4f} < 1 | max(log_q M1)={max_M1:.4f} < 1 | Stratum II={max_str2:+.5f} < 0")
    print("         Term maxima:", ", ".join(f"{k}={v:+.6f}" for k, v in max_term.items()))

verify_bprz_A3_LP(kappa_KS, th_KS, l_KS, "Unconditional kappa=1081/2112, th=7/64, l=25/352")
verify_bprz_A3_LP(kappa_R, Fraction(0, 1), l_R, "Ramanujan     kappa=17/33,     th=0,    l=1/11")

print("\n" + "=" * 78)
print("4. NUMERICAL CHECK OF STATIONARY-PHASE L^1 MELLIN BOUND")
print("=" * 78)

# Smooth bump Psi(u) = exp(-1/(u-0.25) - 1/(4-u)) supported on (0.25, 4)
u_grid = np.linspace(0.26, 3.99, 6000)
du = u_grid[1] - u_grid[0]
psi = np.exp(-1.0 / (u_grid - 0.25) - 1.0 / (4.0 - u_grid))
psi /= psi.max()

ratios = []
for phi0 in [1.0, 10.0, 50.0, 200.0]:
    xi_max = max(30.0, 15.0 * phi0)
    xi_grid = np.linspace(-xi_max, xi_max, 4000)
    dxi = xi_grid[1] - xi_grid[0]
    # f_hat(i xi) = int psi(u) * exp(-2 pi i phi0 u) * u^{i xi - 1} du
    base = psi * np.exp(-2j * np.pi * phi0 * u_grid) / u_grid
    # Evaluate in chunks to keep memory tiny
    l1 = 0.0
    log_u = np.log(u_grid)
    for k0 in range(0, len(xi_grid), 200):
        xis = xi_grid[k0:k0+200, None]
        vals = np.exp(1j * xis * log_u[None, :]) @ base * du
        l1 += np.sum(np.abs(vals)) * dxi
    ratio = l1 / np.sqrt(1.0 + phi0)
    ratios.append(ratio)
    print(f"  phi_0 = {phi0:5.1f}:  L^1(f_hat) = {l1:8.4f},  L^1 / sqrt(1 + phi_0) = {ratio:.4f}")
assert max(ratios) < 5.0 * min(ratios), ratios
print("  [PASS] L^1 norm of Mellin transform scales cleanly as O((1 + phi_0)^{1/2}).")

print("\nALL VERIFICATIONS PASSED.")
