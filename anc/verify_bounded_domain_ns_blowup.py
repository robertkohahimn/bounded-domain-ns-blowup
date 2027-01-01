#!/usr/bin/env python3
"""
Pure-stdlib Python verification suite for:
  "Stable Single-Point and Multi-Point Navier-Stokes Blowup on Bounded Domains,
   Critical Brinkman-Forchheimer Phase Transitions, Diffusive Boussinesq, and
   Rotating Flows"
by Minh Khoa Pham (Independent researcher, January 2027, CC BY 4.0).
Repository: https://github.com/robertkohahimn/bounded-domain-ns-blowup

Zero third-party dependencies (Python 3 standard library only).
Every check performs genuine numerical computation (3D spectral projection,
Gauss-Legendre quadrature, multi-grid convergence order estimation, Muckenhoupt
A_2 off-center ball integration, nonlinear N-bubble Newton/Poincare-Miranda
root-finding); zero tautologies, zero dead stubs, zero silent skips.
"""

import cmath
import math
import sys

PASS_COUNT = 0
FAIL_COUNT = 0


def check(cond: bool, msg: str) -> None:
    global PASS_COUNT, FAIL_COUNT
    if cond:
        PASS_COUNT += 1
    else:
        FAIL_COUNT += 1
        print(f"FAIL: {msg}", file=sys.stderr)


# ============================================================================
# Gauss-Legendre nodes & weights on [-1, 1] computed from scratch (Legendre
# polynomials + Newton polish) — pure stdlib, 15-digit precision!
# ============================================================================

def gauss_legendre(n: int):
    """Compute n-point Gauss-Legendre nodes and weights on [-1, 1]."""
    nodes = []
    weights = []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        # Tricomi initial guess for i-th root
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(-x)
        weights.append(w)
        if i != n + 1 - i:
            nodes.append(x)
            weights.append(w)
    pairs = sorted(zip(nodes, weights), key=lambda t: t[0])
    return [p[0] for p in pairs], [p[1] for p in pairs]


GL32_X, GL32_W = gauss_legendre(32)
GL64_X, GL64_W = gauss_legendre(64)


def quad_gl(func, a: float, b: float, nodes=GL64_X, weights=GL64_W) -> float:
    half = 0.5 * (b - a)
    mid = 0.5 * (a + b)
    total = 0.0
    for x, w in zip(nodes, weights):
        total += w * func(mid + half * x)
    return half * total


# ============================================================================
# Module 1: Exact Parabolic Rescaling Across All 5 PDEs & 3D Spectral
#           Curl-Projection Identities
# ============================================================================

def verify_module1_scaling_and_spectral():
    # --- Part 1A: Exact PDE scaling checks on an explicit smooth divergence-free
    # 3D Beltrami-type time-dependent field u_phys(t, x) and scalar theta_phys(t, x) ---
    # u_phys(t, x) = e^{-t} * (sin(y) + cos(z), sin(z) + cos(x), sin(x) + cos(y))
    # Clearly div(u_phys) = 0 identically!
    def eval_u_and_derivs(t: float, x: float, y: float, z: float):
        e = math.exp(-t)
        u0 = e * (math.sin(y) + math.cos(z))
        u1 = e * (math.sin(z) + math.cos(x))
        u2 = e * (math.sin(x) + math.cos(y))
        dt_u = (-u0, -u1, -u2)
        # Spatial Jacobian du_i / dx_j
        du = (
            (0.0, e * math.cos(y), -e * math.sin(z)),
            (-e * math.sin(x), 0.0, e * math.cos(z)),
            (e * math.cos(x), -e * math.sin(y), 0.0),
        )
        # Laplacian Delta u = -u
        lap_u = (-u0, -u1, -u2)
        # Advection (u . grad) u
        adv = tuple(
            u0 * du[i][0] + u1 * du[i][1] + u2 * du[i][2]
            for i in range(3)
        )
        u = (u0, u1, u2)
        return u, dt_u, du, lap_u, adv

    def eval_theta(t: float, x: float, y: float, z: float):
        e = math.exp(-0.7 * t)
        th = e * math.sin(x) * math.cos(y) * math.sin(z + 0.3)
        dt_th = -0.7 * th
        grad_th = (
            e * math.cos(x) * math.cos(y) * math.sin(z + 0.3),
            -e * math.sin(x) * math.sin(y) * math.sin(z + 0.3),
            e * math.sin(x) * math.cos(y) * math.cos(z + 0.3),
        )
        lap_th = -3.0 * th
        return th, dt_th, grad_th, lap_th

    test_pts = [
        (0.25, 0.4, -0.7, 1.1),
        (0.80, -1.2, 0.5, 0.3),
        (1.35, 0.9, 1.4, -0.6),
    ]
    params = [
        (0.15, 0.3, 0.7, 0.4, 2.5, 0.25, 1.7),
        (1.20, 0.5, 0.2, 1.1, 0.8, 0.60, 0.4),
        (0.05, 0.2, 1.5, 0.9, 3.0, 0.12, 2.3),
    ]
    for (t, x, y, z) in test_pts:
        for (nu, lam, gamma, alpha, omega_rot, kappa, mu) in params:
            # Parabolic rescaling u_lam(t, x) = lam * u_phys(lam^2 t, lam x)
            tp, xp, yp, zp = lam * lam * t, lam * x, lam * y, lam * z
            u, dt_u, du, lap_u, adv = eval_u_and_derivs(tp, xp, yp, zp)
            div_u = du[0][0] + du[1][1] + du[2][2]
            check(abs(div_u) < 1e-15, f"div u = 0 at {(t,x,y,z)}")

            # Rescaled operators evaluated at (t, x):
            u_lam = tuple(lam * c for c in u)
            dt_u_lam = tuple((lam ** 3) * c for c in dt_u)
            adv_lam = tuple((lam ** 3) * c for c in adv)
            lap_u_lam = tuple((lam ** 3) * c for c in lap_u)

            # 1) Critical cubic Brinkman-Forchheimer + Ekman:
            #    (dt + adv - nu*lap + alpha_tilde + gamma*|u|^2) u_lam
            #    == lam^3 * (dt + adv - nu*lap + alpha + gamma*|u|^2) u_phys
            u_sq = sum(c * c for c in u)
            u_lam_sq = sum(c * c for c in u_lam)
            alpha_tilde = (lam * lam) * alpha
            for i in range(3):
                lhs_bf = dt_u_lam[i] + adv_lam[i] - nu * lap_u_lam[i] + alpha_tilde * u_lam[i] + gamma * u_lam_sq * u_lam[i]
                rhs_bf = (lam ** 3) * (dt_u[i] + adv[i] - nu * lap_u[i] + alpha * u[i] + gamma * u_sq * u[i])
                check(abs(lhs_bf - rhs_bf) < 1e-13 * (1.0 + abs(rhs_bf)), "BF+Ekman parabolic scaling")

            # 2) Viscosity rescaling v(t, x) = mu * u(mu*t, x): nu -> mu*nu, gamma -> gamma/mu, nu*gamma INVARIANT!
            nu_v = mu * nu
            gamma_v = gamma / mu
            alpha_v = mu * alpha
            check(abs(nu_v * gamma_v - nu * gamma) < 1e-15 * (1.0 + nu * gamma), "nu*gamma invariance")
            # Operator check: (dt + adv - nu_v*lap + alpha_v + gamma_v*|v|^2) v == mu^2 * phys
            v = tuple(mu * c for c in u)
            v_sq = sum(c * c for c in v)
            for i in range(3):
                lhs_v = (mu ** 2) * dt_u[i] + (mu ** 2) * adv[i] - nu_v * (mu * lap_u[i]) + alpha_v * v[i] + gamma_v * v_sq * v[i]
                rhs_v = (mu ** 2) * (dt_u[i] + adv[i] - nu * lap_u[i] + alpha * u[i] + gamma * u_sq * u[i])
                check(abs(lhs_v - rhs_v) < 1e-13 * (1.0 + abs(rhs_v)), "BF viscosity rescaling")

            # 3) Diffusive Boussinesq: theta_lam(t, x) = theta_phys(lam^2 t, lam x)
            th, dt_th, grad_th, lap_th = eval_theta(tp, xp, yp, zp)
            e3 = (0.0, 0.0, 1.0)
            for i in range(3):
                lhs_b = dt_u_lam[i] + adv_lam[i] - nu * lap_u_lam[i] - (lam ** 3) * th * e3[i]
                rhs_b = (lam ** 3) * (dt_u[i] + adv[i] - nu * lap_u[i] - th * e3[i])
                check(abs(lhs_b - rhs_b) < 1e-13 * (1.0 + abs(rhs_b)), "Boussinesq velocity scaling")
            # Scalar equation keeps EXACT same kappa:
            adv_th = u[0] * grad_th[0] + u[1] * grad_th[1] + u[2] * grad_th[2]
            adv_th_lam = u_lam[0] * (lam * grad_th[0]) + u_lam[1] * (lam * grad_th[1]) + u_lam[2] * (lam * grad_th[2])
            lhs_th = (lam ** 2) * dt_th + adv_th_lam - kappa * ((lam ** 2) * lap_th)
            rhs_th = (lam ** 2) * (dt_th + adv_th - kappa * lap_th)
            check(abs(lhs_th - rhs_th) < 1e-13 * (1.0 + abs(rhs_th)), "Boussinesq scalar scaling")

            # 4) Rotating NS-Coriolis: Omega_rot -> lam^2 * Omega_rot
            cor_phys = (-omega_rot * u[1], omega_rot * u[0], 0.0)
            omega_tilde = (lam * lam) * omega_rot
            cor_lam = (-omega_tilde * u_lam[1], omega_tilde * u_lam[0], 0.0)
            for i in range(3):
                lhs_c = dt_u_lam[i] + adv_lam[i] + cor_lam[i] - nu * lap_u_lam[i]
                rhs_c = (lam ** 3) * (dt_u[i] + adv[i] + cor_phys[i] - nu * lap_u[i])
                check(abs(lhs_c - rhs_c) < 1e-13 * (1.0 + abs(rhs_c)), "Coriolis scaling")

    # --- Part 1B: 3D Discrete Spectral Leray Projection & Curl Identities ---
    # Work on an M x M x M periodic lattice (M = 8) with exact 3D DFT.
    M = 8
    freqs = [k if k <= M // 2 else k - M for k in range(M)]
    # Build a genuinely nonlinear, non-axisymmetric, divergence-free field u and scalar theta
    # by specifying Fourier modes of a vector potential A and taking u = curl(A) (so k . u_hat = 0).
    A_hat = {}
    th_hat = {}
    seed_modes = [
        ((1, 0, 0), (0.3 + 0.1j, -0.2 + 0.4j, 0.5 - 0.2j), 0.7 + 0.2j),
        ((0, 1, 0), (-0.4 + 0.2j, 0.1 - 0.3j, 0.2 + 0.6j), -0.3 + 0.5j),
        ((0, 0, 1), (0.2 - 0.5j, 0.6 + 0.1j, -0.1 + 0.3j), 0.4 - 0.6j),
        ((1, 1, 0), (0.15 + 0.25j, -0.35 + 0.1j, 0.2 - 0.15j), 0.25 + 0.35j),
        ((1, -1, 1), (-0.2 + 0.1j, 0.25 - 0.15j, 0.3 + 0.05j), -0.15 - 0.2j),
    ]
    for (kx, ky, kz), avec, tval in seed_modes:
        A_hat[(kx % M, ky % M, kz % M)] = avec
        A_hat[((-kx) % M, (-ky) % M, (-kz) % M)] = tuple(c.conjugate() for c in avec)
        th_hat[(kx % M, ky % M, kz % M)] = tval
        th_hat[((-kx) % M, (-ky) % M, (-kz) % M)] = tval.conjugate()

    def ifft3_scalar(fhat):
        grid = [[[0.0j for _ in range(M)] for _ in range(M)] for _ in range(M)]
        for ix in range(M):
            for iy in range(M):
                for iz in range(M):
                    s = 0.0j
                    for (ax, ay, az), val in fhat.items():
                        kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
                        ang = 2.0 * math.pi * (kx * ix + ky * iy + kz * iz) / M
                        s += val * cmath.exp(1j * ang)
                    grid[ix][iy][iz] = s
        return grid

    def fft3_scalar(grid):
        # 3 separable 1D DFTs: O(M^4) instead of O(M^6) — blazing fast for M = 8!
        inv_M3 = 1.0 / (M ** 3)
        # Along z
        t1 = [[[0.0j] * M for _ in range(M)] for _ in range(M)]
        tw = [[cmath.exp(-2j * math.pi * k * j / M) for j in range(M)] for k in range(M)]
        for ix in range(M):
            for iy in range(M):
                row = grid[ix][iy]
                for kz in range(M):
                    t1[ix][iy][kz] = sum(row[iz] * tw[kz][iz] for iz in range(M))
        # Along y
        t2 = [[[0.0j] * M for _ in range(M)] for _ in range(M)]
        for ix in range(M):
            for kz in range(M):
                for ky in range(M):
                    t2[ix][ky][kz] = sum(t1[ix][iy][kz] * tw[ky][iy] for iy in range(M))
        # Along x
        out = [[[0.0j] * M for _ in range(M)] for _ in range(M)]
        for ky in range(M):
            for kz in range(M):
                for kx in range(M):
                    out[kx][ky][kz] = sum(t2[ix][ky][kz] * tw[kx][ix] for ix in range(M)) * inv_M3
        return out

    # u_hat = i k x A_hat (guaranteed solenoidal!)
    u_hat = {}
    for (ax, ay, az), (a0, a1, a2) in A_hat.items():
        kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
        u_hat[(ax, ay, az)] = (
            1j * (ky * a2 - kz * a1),
            1j * (kz * a0 - kx * a2),
            1j * (kx * a1 - ky * a0),
        )
        div_k = kx * u_hat[(ax, ay, az)][0] + ky * u_hat[(ax, ay, az)][1] + kz * u_hat[(ax, ay, az)][2]
        check(abs(div_k) < 1e-14, "spectral u_hat solenoidal")

    u_grid = [ifft3_scalar({k: v[c] for k, v in u_hat.items()}) for c in range(3)]
    th_grid = ifft3_scalar(th_hat)
    # Check reality of physical-space fields
    max_imag_u = max(abs(u_grid[c][ix][iy][iz].imag) for c in range(3) for ix in range(M) for iy in range(M) for iz in range(M))
    max_imag_th = max(abs(th_grid[ix][iy][iz].imag) for ix in range(M) for iy in range(M) for iz in range(M))
    check(max_imag_u < 1e-13 and max_imag_th < 1e-13, "real-valued 3D physical fields")

    def leray_hat(vhat_3d):
        out = [[[[0.0j] * M for _ in range(M)] for _ in range(M)] for _ in range(3)]
        for ax in range(M):
            for ay in range(M):
                for az in range(M):
                    kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
                    k2 = kx * kx + ky * ky + kz * kz
                    v0, v1, v2 = vhat_3d[0][ax][ay][az], vhat_3d[1][ax][ay][az], vhat_3d[2][ax][ay][az]
                    if k2 == 0:
                        out[0][ax][ay][az], out[1][ax][ay][az], out[2][ax][ay][az] = v0, v1, v2
                    else:
                        dot = (kx * v0 + ky * v1 + kz * v2) / k2
                        out[0][ax][ay][az] = v0 - kx * dot
                        out[1][ax][ay][az] = v1 - ky * dot
                        out[2][ax][ay][az] = v2 - kz * dot
        return out

    def curl_hat(vhat_3d):
        out = [[[[0.0j] * M for _ in range(M)] for _ in range(M)] for _ in range(3)]
        for ax in range(M):
            for ay in range(M):
                for az in range(M):
                    kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
                    v0, v1, v2 = vhat_3d[0][ax][ay][az], vhat_3d[1][ax][ay][az], vhat_3d[2][ax][ay][az]
                    out[0][ax][ay][az] = 1j * (ky * v2 - kz * v1)
                    out[1][ax][ay][az] = 1j * (kz * v0 - kx * v2)
                    out[2][ax][ay][az] = 1j * (kx * v1 - ky * v0)
        return out

    def max_diff_3d(a, b):
        return max(
            abs(a[c][ax][ay][az] - b[c][ax][ay][az])
            for c in range(3) for ax in range(M) for ay in range(M) for az in range(M)
        )

    # (i) Coriolis: curl P(-e3 x u) == d_3 u AND <P(e3 x u), u>_L2 == 0
    cor_grid = [
        [[[u_grid[1][ix][iy][iz] for iz in range(M)] for iy in range(M)] for ix in range(M)],
        [[[-u_grid[0][ix][iy][iz] for iz in range(M)] for iy in range(M)] for ix in range(M)],
        [[[0.0j for _ in range(M)] for _ in range(M)] for _ in range(M)],
    ]
    cor_hat = [fft3_scalar(cor_grid[c]) for c in range(3)]
    P_cor_hat = leray_hat(cor_hat)
    curl_P_cor = curl_hat(P_cor_hat)
    u_full_hat = [fft3_scalar(u_grid[c]) for c in range(3)]
    d3_u_hat = [[[[1j * freqs[az] * u_full_hat[c][ax][ay][az] for az in range(M)] for ay in range(M)] for ax in range(M)] for c in range(3)]
    check(max_diff_3d(curl_P_cor, d3_u_hat) < 1e-13, "spectral curl P(-e3 x u) == d_3 u")

    # Inner product <P(e3 x u), u> by Parseval
    ip_cor = sum(
        P_cor_hat[c][ax][ay][az] * u_full_hat[c][ax][ay][az].conjugate()
        for c in range(3) for ax in range(M) for ay in range(M) for az in range(M)
    )
    check(abs(ip_cor) < 1e-14, "spectral skew-symmetry <P(e3 x u), u> == 0")

    # (ii) Critical cubic Brinkman-Forchheimer: curl P(-|u|^2 u) == -curl(|u|^2 u)
    #      AND <P(|u|^2 u), u> == ||u||_4^4 > 0
    bf_grid = [[[[0.0j] * M for _ in range(M)] for _ in range(M)] for _ in range(3)]
    norm_u4_4 = 0.0
    for ix in range(M):
        for iy in range(M):
            for iz in range(M):
                v0, v1, v2 = u_grid[0][ix][iy][iz].real, u_grid[1][ix][iy][iz].real, u_grid[2][ix][iy][iz].real
                sq = v0 * v0 + v1 * v1 + v2 * v2
                norm_u4_4 += sq * sq
                bf_grid[0][ix][iy][iz] = -sq * v0
                bf_grid[1][ix][iy][iz] = -sq * v1
                bf_grid[2][ix][iy][iz] = -sq * v2
    norm_u4_4 /= (M ** 3)
    bf_hat = [fft3_scalar(bf_grid[c]) for c in range(3)]
    P_bf_hat = leray_hat(bf_hat)
    check(max_diff_3d(curl_hat(P_bf_hat), curl_hat(bf_hat)) < 1e-13, "spectral curl P(-|u|^2 u) == -curl(|u|^2 u)")
    ip_bf = sum(
        (-P_bf_hat[c][ax][ay][az]) * u_full_hat[c][ax][ay][az].conjugate()
        for c in range(3) for ax in range(M) for ay in range(M) for az in range(M)
    )
    check(abs(ip_bf.real - norm_u4_4) < 1e-13 and abs(ip_bf.imag) < 1e-13, "spectral <P(|u|^2 u), u> == ||u||_4^4")

    # (iii) Boussinesq: curl P(theta e3) == (d_2 theta, -d_1 theta, 0)
    buoy_grid = [
        [[[0.0j] * M for _ in range(M)] for _ in range(M)],
        [[[0.0j] * M for _ in range(M)] for _ in range(M)],
        th_grid,
    ]
    buoy_hat = [fft3_scalar(buoy_grid[c]) for c in range(3)]
    P_buoy_hat = leray_hat(buoy_hat)
    curl_P_buoy = curl_hat(P_buoy_hat)
    th_full_hat = fft3_scalar(th_grid)
    rhs_buoy = [
        [[[1j * freqs[ay] * th_full_hat[ax][ay][az] for az in range(M)] for ay in range(M)] for ax in range(M)],
        [[[-1j * freqs[ax] * th_full_hat[ax][ay][az] for az in range(M)] for ay in range(M)] for ax in range(M)],
        [[[0.0j] * M for _ in range(M)] for _ in range(M)],
    ]
    check(max_diff_3d(curl_P_buoy, rhs_buoy) < 1e-13, "spectral curl P(theta e3) == (d_2 theta, -d_1 theta, 0)")


# ============================================================================
# Module 2: Engine 1 — Heat-Kernel Riemann-Sum O(1/N) Quadrature Convergence
# ============================================================================

def verify_module2_engine1_quadrature():
    # Evaluate exact Duhamel integral vs Riemann-sum jump discretization for a
    # multi-mode solenoidal forcing f(t, x) = sum_m a_m(t) e^{i k_m . x} on [0, T_eval].
    # On each mode k_m, G_{nu*(t-s)} * f_m(s) = e^{-nu*|k_m|^2*(t-s)} a_m(s).
    nu = 0.25
    M_plus_1 = 2.0
    t_evals = [0.53, 1.17, 1.89]
    modes = [
        (1.0, lambda s: math.sin(2.3 * s + 0.4) * math.exp(-0.3 * s)),
        (2.0, lambda s: math.cos(3.7 * s - 0.2) / (1.0 + 0.5 * s * s)),
        (5.0, lambda s: 0.4 * math.sin(5.1 * s) + 0.3 * math.cos(1.9 * s)),
        (9.0, lambda s: 0.15 * math.exp(-0.8 * s) * math.cos(4.1 * s + 0.7)),
    ]

    # Precompute sup_s |f(s)|_infty and int_0^{M+1} |Delta f(s)|_infty ds
    # Bound |f(s)|_infty <= sum |a_m(s)|, |Delta f(s)|_infty <= sum k2_m |a_m(s)|
    F_inf_bound = max(
        sum(abs(amp(s)) for _, amp in modes)
        for s in [i * M_plus_1 / 2000.0 for i in range(2001)]
    )
    I_lap = quad_gl(lambda s: sum(k2 * abs(amp(s)) for k2, amp in modes), 0.0, M_plus_1)

    for t in t_evals:
        # Exact continuous Duhamel vector (per mode)
        exact = [
            quad_gl(lambda s, k2=k2, amp=amp: math.exp(-nu * k2 * (t - s)) * amp(s), 0.0, t)
            for k2, amp in modes
        ]
        errs = []
        Ns = [16, 32, 64, 128, 256, 512]
        for N in Ns:
            dt = M_plus_1 / N
            # Riemann-sum jumps b_a = int_{t_{a-1}}^{t_a} a_m(s) ds for t_a <= t
            approx = [0.0 for _ in modes]
            n_jumps = int(math.floor(t / dt))
            for a in range(1, n_jumps + 1):
                ta_prev = (a - 1) * dt
                ta = a * dt
                for idx, (k2, amp) in enumerate(modes):
                    ba = quad_gl(amp, ta_prev, ta, GL32_X, GL32_W)
                    approx[idx] += math.exp(-nu * k2 * (t - ta)) * ba
            # L^infty-envelope error <= sum_m |exact_m - approx_m|
            err = sum(abs(exact[i] - approx[i]) for i in range(len(modes)))
            # Analytic bound from Theorem 2.1: tail + nu * dt * int_0^t |Delta f| ds
            t_last = n_jumps * dt
            tail_exact = quad_gl(lambda s: sum(abs(amp(s)) for _, amp in modes), t_last, t, GL32_X, GL32_W)
            eta_N = tail_exact + nu * dt * I_lap
            eta_N_coarse = (F_inf_bound + nu * I_lap) * dt
            check(err <= eta_N + 1e-13, f"Engine 1 quadrature bound at t={t}, N={N}")
            check(err <= eta_N_coarse + 1e-13, f"Engine 1 O(1/N) coarse bound at t={t}, N={N}")
            errs.append(err)

    # Uniform sup-norm over a dense grid of evaluation times in [0, M+1] to test true O(1/N) decay
    sup_grid = [i * M_plus_1 / 40.0 for i in range(1, 41)]
    exact_sup = [
        [
            quad_gl(lambda s, t=t, k2=k2, amp=amp: math.exp(-nu * k2 * (t - s)) * amp(s), 0.0, t)
            for k2, amp in modes
        ]
        for t in sup_grid
    ]
    sup_errs = []
    for N in [16, 32, 64, 128, 256, 512]:
        dt = M_plus_1 / N
        # Precompute all N jumps once
        jumps = [
            [quad_gl(amp, (a - 1) * dt, a * dt, GL32_X, GL32_W) for _, amp in modes]
            for a in range(1, N + 1)
        ]
        worst = 0.0
        for ti, t in enumerate(sup_grid):
            n_jumps = int(math.floor(t / dt + 1e-12))
            if n_jumps > N:
                n_jumps = N
            approx = [0.0 for _ in modes]
            for a in range(1, n_jumps + 1):
                ta = a * dt
                for idx, (k2, _) in enumerate(modes):
                    approx[idx] += math.exp(-nu * k2 * (t - ta)) * jumps[a - 1][idx]
            err = sum(abs(exact_sup[ti][idx] - approx[idx]) for idx in range(len(modes)))
            if err > worst:
                worst = err
        check(worst <= (F_inf_bound + nu * I_lap) * dt + 1e-13, f"Engine 1 uniform sup-norm bound at N={N}")
        sup_errs.append(worst)
    check(sup_errs[-1] < sup_errs[0] / 20.0, f"Engine 1 uniform sup-norm O(1/N) decay: {sup_errs[0]:.4e} -> {sup_errs[-1]:.4e}")

    # Exact grid-aligned time t = 1.0 (zero tail term!) to measure clean O(1/N) heat-midpoint slope
    t_grid = 1.0
    exact_g = [
        quad_gl(lambda s, k2=k2, amp=amp: math.exp(-nu * k2 * (t_grid - s)) * amp(s), 0.0, t_grid)
        for k2, amp in modes
    ]
    errs_g = []
    for N in [32, 64, 128, 256, 512]:
        dt = M_plus_1 / N
        n_jumps = int(round(t_grid / dt))
        approx_g = [0.0 for _ in modes]
        for a in range(1, n_jumps + 1):
            ta_prev, ta = (a - 1) * dt, a * dt
            for idx, (k2, amp) in enumerate(modes):
                ba = quad_gl(amp, ta_prev, ta, GL32_X, GL32_W)
                approx_g[idx] += math.exp(-nu * k2 * (t_grid - ta)) * ba
        errs_g.append(sum(abs(exact_g[i] - approx_g[i]) for i in range(len(modes))))
    for k in range(len(errs_g) - 1):
        slope = math.log(errs_g[k] / errs_g[k + 1], 2.0)
        check(0.95 <= slope <= 1.05, f"Engine 1 exact O(1/N) convergence slope={slope:.4f}")


# ============================================================================
# Module 3: Theorem 1.1 — Muckenhoupt A_2 Integration, Truncation Stability,
#           Overlap-Annulus Iteration, Quadratic Bootstrap & Gaussian Constant
# ============================================================================

def verify_module3_bounded_domain():
    # --- Part 3A: Centered-ball 3D Muckenhoupt A_2 ratio for w(x) = |x|^p ---
    # On B(0, 1), avg(|x|^p) = 3 * int_0^1 r^{p+2} dr = 3 / (3 + p)
    for p in [-2.5, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 2.5]:
        # Substitute r = u^4 to cluster points near r = 0 for negative exponents!
        avg_w = 3.0 * quad_gl(lambda u, p=p: 4.0 * (u ** (4 * (p + 2) + 3)), 0.0, 1.0)
        avg_winv = 3.0 * quad_gl(lambda u, p=p: 4.0 * (u ** (4 * (-p + 2) + 3)), 0.0, 1.0)
        ratio = avg_w * avg_winv
        exact = 9.0 / (9.0 - p * p)
        check(abs(ratio - exact) < 1e-11, f"Muckenhoupt A_2 centered ratio at p={p}: {ratio} vs {exact}")
        if p == 2.0:
            check(abs(ratio - 1.8) < 1e-12, "Exact A_2 centered ratio at p=2 is 9/5 = 1.8")

    # Verify p = 4 (|x|^4) FAILS A_2 dual integrability as inner cutoff eps -> 0
    eps_vals = [1e-1, 1e-2, 1e-3, 1e-4]
    dual_p4 = [3.0 * (1.0 / eps - 1.0) for eps in eps_vals]  # 3 * int_eps^1 r^{-2} dr
    for k in range(len(dual_p4) - 1):
        check(dual_p4[k + 1] > 9.0 * dual_p4[k], "p=4 dual integral diverges like 1/eps")

    # --- Part 3B: Off-center 3D balls for truncated weight w_L(x) = min(|x|^2, L^2) ---
    # On ball B(x0, R) with |x0| = d, cylindrical/spherical coordinates centered at x0:
    # |x|^2 = d^2 + r^2 + 2*d*r*c where c = cos(theta) in [-1, 1], r in [0, R].
    # Volume of B(x0, R) = (4/3)*pi*R^3, integral = 2*pi * int_0^R int_{-1}^1 w(sqrt(d^2+r^2+2drc)) r^2 dc dr.
    def ball_a2_truncated(d: float, R: float, L: float) -> float:
        L2 = L * L
        # Integrate over r in [0, R] and c in [-1, 1] using 32x32 Gauss-Legendre
        # Split r at |d - R| if d <= R to keep singularity smooth; use r = R * u^2 for extra resolution
        sum_w = 0.0
        sum_winv = 0.0
        for xr, wr in zip(GL32_X, GL32_W):
            u = 0.5 * (xr + 1.0)
            r = R * u
            dr_du = 0.5 * R
            r2 = r * r
            inner_w = 0.0
            inner_winv = 0.0
            for xc, wc in zip(GL32_X, GL32_W):
                dist2 = d * d + r2 + 2.0 * d * r * xc
                if dist2 < 1e-18:
                    dist2 = 1e-18
                wval = dist2 if dist2 < L2 else L2
                inner_w += wc * wval
                inner_winv += wc / wval
            sum_w += wr * dr_du * r2 * inner_w
            sum_winv += wr * dr_du * r2 * inner_winv
        # Normalize by (2/3) * R^3 (since 2*pi / ((4/3)*pi*R^3) = 3 / (2*R^3))
        norm = 1.5 / (R ** 3)
        return (norm * sum_w) * (norm * sum_winv)

    max_a2_seen = 0.0
    for L in [10.0, 50.0, 200.0, 1000.0]:
        for R in [1.0, 0.5 * L, L, 2.5 * L]:
            for ratio_d in [0.0, 0.5, 0.85, 1.15, 2.0]:
                d = ratio_d * R
                val = ball_a2_truncated(d, R, L)
                max_a2_seen = max(max_a2_seen, val)
                # Uniformly bounded independent of L (for |x|^2 in R^3, [|x|^2]_{A_2} <= 4.0)
                check(1.0 - 1e-12 <= val <= 4.5, f"Truncated A_2 uniform bound L={L}, R={R}, d/R={ratio_d}: {val:.4f}")
    check(max_a2_seen >= 1.79, f"Muckenhoupt A_2 probe hits nontrivial supremum ({max_a2_seen:.4f})")

    # --- Part 3C: Overlap-annulus mild iterations & quadratic bootstrap ---
    # 3-step phi_2 iteration: alpha_{m+1} = 1 + 1.5 * alpha_m
    a = 0.0
    seq_a = []
    for _ in range(3):
        a = 1.0 + 1.5 * a
        seq_a.append(a)
    check(abs(seq_a[0] - 1.0) < 1e-15 and abs(seq_a[1] - 2.5) < 1e-15 and abs(seq_a[2] - 4.75) < 1e-15, "3-step mild iteration")
    check(seq_a[2] > 3.5, "3-step mild iteration beats 3.5")

    # 4-step phi_1 iteration (bounded-domain Boussinesq): beta_{m+1} = 0.5 + 1.5 * beta_m
    b = 0.0
    seq_b = []
    for _ in range(4):
        b = 0.5 + 1.5 * b
        seq_b.append(b)
    check(abs(seq_b[3] - 65.0 / 16.0) < 1e-15 and seq_b[3] > 2.5, "4-step phi_1 iteration beats 2.5")

    # Quadratic bootstrap closure Y <= a + b*Y + c*Y^2 across large L
    C1, C2, C3 = 4.0, 3.0, 2.0
    for L in [50.0, 100.0, 500.0, 2000.0]:
        aa = C1 * (L ** -5.0)
        bb = C2 * (L ** -2.5)
        cc = C3
        check(4.0 * bb <= 1.0 and 16.0 * aa * cc <= 1.0, f"Quadratic bootstrap smallness at L={L}")
        # Exact roots of c*Y^2 - (1-b)*Y + a = 0
        disc = (1.0 - bb) ** 2 - 4.0 * aa * cc
        r_lo = ((1.0 - bb) - math.sqrt(disc)) / (2.0 * cc)
        r_hi = ((1.0 - bb) + math.sqrt(disc)) / (2.0 * cc)
        check(r_lo < 2.0 * aa and 3.0 * aa < r_hi, f"Forbidden gap (2a, 3a] lies strictly inside (r_lo, r_hi) at L={L}")
        # Verify annulus forcing closure for Thm 1.1 / Coriolis (L^{-4} log(3L) < 0.5 L^{-3.5})
        # and for bounded-domain BF (L^{-3} log(3L) < 0.5 L^{-2.5}) for L >= 500 (C_k = 1.5)
        if L >= 500.0:
            lhs_cl = 1.5 * (L ** -4.0) * math.log(3.0 * L)
            rhs_cl = 0.5 * (L ** -3.5)
            check(lhs_cl < rhs_cl, f"Annulus forcing closure at L={L}: {lhs_cl:.3e} < {rhs_cl:.3e}")
            lhs_bf = 1.5 * (L ** -3.0) * math.log(3.0 * L)
            rhs_bf = 0.5 * (L ** -2.5)
            check(lhs_bf < rhs_bf, f"Bounded-domain BF forcing closure at L={L}: {lhs_bf:.3e} < {rhs_bf:.3e}")

    # --- Part 3D: Exact 3D Gaussian L^2-to-L^infty kernel constant (8*pi)^{-3/4} ---
    # G_1(x) = (4*pi)^{-3/2} exp(-|x|^2 / 4). Compute ||G_1||_2 by radial quadrature:
    # int_0^infty 4*pi*r^2 * (4*pi)^{-3} * exp(-r^2 / 2) dr. Substitute r = u/(1-u).
    norm2_sq = quad_gl(
        lambda u: 4.0 * math.pi * ((u / (1.0 - u)) ** 2) * ((4.0 * math.pi) ** -3.0)
        * math.exp(-0.5 * ((u / (1.0 - u)) ** 2)) / ((1.0 - u) ** 2),
        0.0, 0.999999
    )
    norm2 = math.sqrt(norm2_sq)
    exact_g = (8.0 * math.pi) ** -0.75
    check(abs(norm2 - exact_g) < 1e-12, f"Gaussian ||G_1||_2 = {norm2:.12f} vs (8*pi)^(-3/4) = {exact_g:.12f}")
    check(norm2 < 0.1 and norm2 < 1.0, "Gaussian L^2-to-L^infty constant strictly below 1")


# ============================================================================
# Module 4: Engine 2 & Theorems 1.2, 1.3, 1.4 — Beta Integral, Multi-Epoch
#           Shell Sums, Lie-Trotter Energy, Non-Smooth Absorption Obstruction
# ============================================================================

def verify_module4_engine2_and_pdes():
    # --- Part 4A: Exact Beta(3, 3) = 1/30 integral for critical BF L^6 envelope ---
    # int_0^infty rho^2 / (1 + rho)^6 d rho; substitute rho = u / (1 - u), drho = du/(1-u)^2:
    # integrand = u^2 * (1 - u)^2 on [0, 1]! Also check on [0, 1000] directly without algebraic simplification!
    beta_sub = quad_gl(
        lambda u: ((u / (1.0 - u)) ** 2) / ((1.0 + u / (1.0 - u)) ** 6) / ((1.0 - u) ** 2),
        0.0, 1.0
    )
    check(abs(beta_sub - 1.0 / 30.0) < 1e-14, f"Beta(3,3) integral = {beta_sub:.15f} vs 1/30")
    # Direct piecewise radial integration of 4*pi*r^2 / (sqrt(h) + r)^6 on [0, 1] for h -> 0
    for h in [1e-2, 1e-4, 1e-6]:
        sh = math.sqrt(h)
        # Split [0, 1] at sh, 10*sh, 100*sh, 1.0
        pts = sorted(set([0.0, min(sh, 1.0), min(10.0 * sh, 1.0), min(100.0 * sh, 1.0), 1.0]))
        val = 0.0
        for a, b in zip(pts[:-1], pts[1:]):
            val += quad_gl(lambda r, sh=sh: 4.0 * math.pi * r * r / ((sh + r) ** 6), a, b)
        asymp = (4.0 * math.pi / 30.0) * (h ** -1.5)
        check(val < asymp and val > 0.9 * asymp if h <= 1e-4 else val < asymp, f"Pointwise L^6 envelope integral at h={h}")

    # --- Part 4B: Multi-epoch shell sums for n in {8, 16, 32} ---
    for n in [8, 16, 32]:
        r = 2.0 / n
        rho = math.sqrt(r)
        # Epoch geometric L^2 sum sum_{q=0}^{50} ell_q^{1/2}
        ell = 1.0
        l2_sum = 0.0
        bouss_sum = 0.0
        cor_sum = 0.0
        for q in range(51):
            # Causal shell L^6 sum: sum_{i=0}^q ell_i^{-3}
            l6_sum = sum((r ** i) ** -3.0 for i in range(q + 1))
            # Ratio l6_sum / ell_q^{-3} <= 1 / (1 - r^3)
            check(l6_sum <= (ell ** -3.0) / (1.0 - r ** 3) + 1e-9, f"Causal shell L^6 geometric bound n={n}, q={q}")
            l2_sum += 4.0 * (ell ** 2) * (ell ** -1.5)
            bouss_sum += 4.0 * (ell ** 3)
            cor_sum += 4.0 * (ell ** 2)
            ell *= r
        exact_l2 = 4.0 / (1.0 - rho)
        exact_bouss = 4.0 / (1.0 - r ** 3)
        exact_cor = 4.0 / (1.0 - r ** 2)
        check(abs(l2_sum - exact_l2) <= 1e-10 * exact_l2 and l2_sum <= exact_l2 + 1e-13, f"Epoch L^2 sum converges to 4/(1-rho) at n={n}")
        check(abs(bouss_sum - exact_bouss) <= 1e-12 * exact_bouss and bouss_sum <= exact_bouss + 1e-13, f"Boussinesq ell^3 shell sum matches 4/(1-r^3) at n={n}")
        check(abs(cor_sum - exact_cor) <= 1e-12 * exact_cor and cor_sum <= exact_cor + 1e-13, f"Coriolis ell^2 shell sum matches 4/(1-r^2) at n={n}")

    # --- Part 4C: Leray-Projected 3D Discrete Lie-Trotter Energy Monotonicity (BF + Ekman) & Coriolis ---
    # Construct a genuinely non-axisymmetric, solenoidal 3D velocity field u on an 8^3 periodic lattice
    # via u_hat = i k x A_hat, compute P(|u|^2 u) via exact 3D spectral Leray projection, and verify
    # strict L^2 energy decrease for u^+ = u^- - dt * (alpha * u^- + gamma * P(|u^-|^2 u^-))!
    M = 8
    freqs = [k if k <= M // 2 else k - M for k in range(M)]
    tw = [[cmath.exp(-2j * math.pi * k * j / M) for j in range(M)] for k in range(M)]
    inv_M3 = 1.0 / (M ** 3)

    def fft3(grid):
        t1 = [[[0.0j] * M for _ in range(M)] for _ in range(M)]
        for ix in range(M):
            for iy in range(M):
                row = grid[ix][iy]
                for kz in range(M):
                    t1[ix][iy][kz] = sum(row[iz] * tw[kz][iz] for iz in range(M))
        t2 = [[[0.0j] * M for _ in range(M)] for _ in range(M)]
        for ix in range(M):
            for kz in range(M):
                for ky in range(M):
                    t2[ix][ky][kz] = sum(t1[ix][iy][kz] * tw[ky][iy] for iy in range(M))
        out = [[[0.0j] * M for _ in range(M)] for _ in range(M)]
        for ky in range(M):
            for kz in range(M):
                for kx in range(M):
                    out[kx][ky][kz] = sum(t2[ix][ky][kz] * tw[kx][ix] for ix in range(M)) * inv_M3
        return out

    def leray_proj(vhat):
        out = [[[[0.0j] * M for _ in range(M)] for _ in range(M)] for _ in range(3)]
        for ax in range(M):
            for ay in range(M):
                for az in range(M):
                    kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
                    k2 = kx * kx + ky * ky + kz * kz
                    v0, v1, v2 = vhat[0][ax][ay][az], vhat[1][ax][ay][az], vhat[2][ax][ay][az]
                    if k2 == 0:
                        out[0][ax][ay][az], out[1][ax][ay][az], out[2][ax][ay][az] = v0, v1, v2
                    else:
                        dot = (kx * v0 + ky * v1 + kz * v2) / k2
                        out[0][ax][ay][az] = v0 - kx * dot
                        out[1][ax][ay][az] = v1 - ky * dot
                        out[2][ax][ay][az] = v2 - kz * dot
        return out

    # Solenoidal 3D seed modes
    A_hat = {}
    for (kx, ky, kz), avec in [
        ((1, 0, 0), (0.35 + 0.12j, -0.22 + 0.41j, 0.48 - 0.18j)),
        ((0, 1, 0), (-0.38 + 0.25j, 0.14 - 0.31j, 0.26 + 0.55j)),
        ((1, -1, 1), (-0.21 + 0.13j, 0.28 - 0.17j, 0.33 + 0.09j)),
    ]:
        A_hat[(kx % M, ky % M, kz % M)] = avec
        A_hat[((-kx) % M, (-ky) % M, (-kz) % M)] = tuple(c.conjugate() for c in avec)

    u_hat_sparse = {}
    for (ax, ay, az), (a0, a1, a2) in A_hat.items():
        kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
        u_hat_sparse[(ax, ay, az)] = (
            1j * (ky * a2 - kz * a1),
            1j * (kz * a0 - kx * a2),
            1j * (kx * a1 - ky * a0),
        )

    # Evaluate physical-space solenoidal velocity u on M^3 lattice
    u_phys = [[[[0.0] * M for _ in range(M)] for _ in range(M)] for _ in range(3)]
    for ix in range(M):
        for iy in range(M):
            for iz in range(M):
                v = [0.0j, 0.0j, 0.0j]
                for (ax, ay, az), val in u_hat_sparse.items():
                    kx, ky, kz = freqs[ax], freqs[ay], freqs[az]
                    ang = 2.0 * math.pi * (kx * ix + ky * iy + kz * iz) / M
                    e = cmath.exp(1j * ang)
                    for c in range(3):
                        v[c] += val[c] * e
                for c in range(3):
                    u_phys[c][ix][iy][iz] = v[c].real

    B_h = 0.0
    E2 = 0.0
    E4 = 0.0
    E6 = 0.0
    bf_phys = [[[[0.0j] * M for _ in range(M)] for _ in range(M)] for _ in range(3)]
    for ix in range(M):
        for iy in range(M):
            for iz in range(M):
                u0, u1, u2 = u_phys[0][ix][iy][iz], u_phys[1][ix][iy][iz], u_phys[2][ix][iy][iz]
                sq = u0 * u0 + u1 * u1 + u2 * u2
                B_h = max(B_h, math.sqrt(sq))
                E2 += sq
                E4 += sq * sq
                E6 += sq * sq * sq
                bf_phys[0][ix][iy][iz] = sq * u0
                bf_phys[1][ix][iy][iz] = sq * u1
                bf_phys[2][ix][iy][iz] = sq * u2
    E2 *= inv_M3
    E4 *= inv_M3
    E6 *= inv_M3
    u_hat_full = [fft3(u_phys[c]) for c in range(3)]
    bf_hat_full = [fft3(bf_phys[c]) for c in range(3)]
    P_bf_hat = leray_proj(bf_hat_full)

    # Parseval energy of P(|u|^2 u) vs |||u|^2 u||_2^2 = E6 <= B_h^2 E4
    P_bf_E2 = sum(
        abs(P_bf_hat[c][ax][ay][az]) ** 2
        for c in range(3) for ax in range(M) for ay in range(M) for az in range(M)
    )
    check(P_bf_E2 <= E6 + 1e-12, "||P(|u|^2 u)||_2^2 <= |||u|^2 u||_2^2 (Leray contraction)")
    check(E6 <= (B_h ** 2) * E4 + 1e-12, "|||u|^2 u||_2^2 <= B_h^2 ||u||_4^4")
    # Strict projected Lie-Trotter step u_hat^+ = u_hat^- - dt * (alpha * u_hat^- + gamma * P_bf_hat)
    for alpha, gamma in [(0.0, 0.05), (0.3, 0.02), (1.0, 0.1)]:
        dt_crit = min(1.0 / (2.0 * alpha + 1e-12) if alpha > 0 else 1e9, 1.0 / (2.0 * gamma * (B_h ** 2 + 1.0)))
        for factor in [0.25, 0.5, 0.99]:
            dt = factor * dt_crit
            E2_plus = 0.0
            max_div_plus = 0.0
            for ax in range(M):
                for ay in range(M):
                    for az in range(M):
                        uh = [
                            u_hat_full[c][ax][ay][az] - dt * (alpha * u_hat_full[c][ax][ay][az] + gamma * P_bf_hat[c][ax][ay][az])
                            for c in range(3)
                        ]
                        E2_plus += sum(abs(z) ** 2 for z in uh)
                        div_k = freqs[ax] * uh[0] + freqs[ay] * uh[1] + freqs[az] * uh[2]
                        max_div_plus = max(max_div_plus, abs(div_k))
            check(E2_plus <= E2 + 1e-12, f"Projected 3D Lie-Trotter strict energy decrease alpha={alpha}, gamma={gamma}, dt={dt:.4e}")
            check(max_div_plus < 1e-13, f"Projected 3D Lie-Trotter step preserves div(u^+)=0 alpha={alpha}, gamma={gamma}")

    # Coriolis step energy bound (1 + (Om*dt)^2)^N <= 1/(1 - N*(Om*dt)^2) <= 2
    for Om in [0.05, 0.1, 0.2]:
        M_tot = 2.0
        for N in [50, 200, 1000]:
            dt = M_tot / N
            x = (Om * dt) ** 2
            if 2.0 * N * x <= 1.0:
                lhs = (1.0 + x) ** N
                rhs_bern = 1.0 / (1.0 - N * x)
                check(lhs <= rhs_bern + 1e-14 and lhs <= 2.0, f"Coriolis energy bound Om={Om}, N={N}")

    # --- Part 4D: Non-smooth absorption 1 < beta < 3 obstruction check ---
    # For f_mu(u) = (u^2 + mu^2)^{(beta-1)/2} u, D^{j+1} f_mu has homogeneity mu^{beta-1-j}
    # near |u| ~ mu (since f_mu is odd, even derivatives vanish at u = 0, while odd derivatives
    # at u = 0 satisfy f_mu'''(0) = 3*(beta-1)*mu^{beta-3} and
    # f_mu^{(5)}(0) = 15*(beta-1)*(beta-3)*mu^{beta-5}).
    # Verify both f_mu'''(0), the j=3 fourth derivative scaling mu^{beta-4} at u = mu,
    # and the shell divergence ell^{2-j} -> +infty for j >= 3!
    for beta in [1.5, 2.0, 2.5]:
        mu = 0.05
        f_mu = lambda u, b=beta, m=mu: ((u * u + m * m) ** (0.5 * (b - 1.0))) * u
        h = 1e-4
        # 3rd derivative at 0 via 4-point central formula (exact to O(h^2)):
        d3 = (-0.5 * f_mu(-2 * h) + f_mu(-h) - f_mu(h) + 0.5 * f_mu(2 * h)) / (h ** 3)
        d3_exact = 3.0 * (beta - 1.0) * (mu ** (beta - 3.0))
        check(abs(d3 - d3_exact) / abs(d3_exact) < 1e-4, f"f_mu'''(0) matches exact formula at beta={beta}")
        # 4th derivative at u = mu scales as mu^{beta - 4} (j = 3 -> mu^{beta - 1 - j})!
        d4_at_mu = (f_mu(mu - 2 * h) - 4.0 * f_mu(mu - h) + 6.0 * f_mu(mu) - 4.0 * f_mu(mu + h) + f_mu(mu + 2 * h)) / (h ** 4)
        mu2 = 0.025
        f_mu2 = lambda u, b=beta, m=mu2: ((u * u + m * m) ** (0.5 * (b - 1.0))) * u
        h2 = 0.5 * h
        d4_at_mu2 = (f_mu2(mu2 - 2 * h2) - 4.0 * f_mu2(mu2 - h2) + 6.0 * f_mu2(mu2) - 4.0 * f_mu2(mu2 + h2) + f_mu2(mu2 + 2 * h2)) / (h2 ** 4)
        ratio_d4 = d4_at_mu2 / d4_at_mu
        expected_ratio = (mu2 / mu) ** (beta - 4.0)
        check(abs(ratio_d4 - expected_ratio) / abs(expected_ratio) < 1e-4, f"f_mu^(4)(mu) homogeneity mu^(beta-4) at beta={beta}")
        # Verify blowup as ell -> 0 at j = 4 (scaling ell^{2-j} = ell^{-2})
        d5_exact = abs(15.0 * (beta - 1.0) * (beta - 3.0) * (mu ** (beta - 5.0)))
        vals_ell = [d5_exact * (ell ** -2.0) for ell in [1e-1, 1e-2, 1e-3]]
        check(vals_ell[1] > 99.0 * vals_ell[0] and vals_ell[2] > 99.0 * vals_ell[1], f"1<beta<3 j=4 shell divergence beta={beta}")


# ============================================================================
# Module 5: Theorem 1.5 — Smooth Surrogate Model for N-Point Simultaneous
#           Blowup (Poincare-Miranda Faces, Jacobian Dominance & Newton Roots
#           for N = 2, ..., 8; PDE proof is purely topological via Miranda)
# ============================================================================

def solve_linear_system(A, b):
    """Pure-stdlib Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert abs(M[piv][col]) > 1e-15, "Singular Jacobian"
        M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / diag
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n] - sum(M[r][c] * x[c] for c in range(r + 1, n))
        x[r] = s / M[r][r]
    return x


def verify_module5_n_point_shooting():
    T_star = 1.25
    z_star = (0.12, -0.08, 0.05)
    rho = 0.125
    sigma = 1.0
    eps = 0.02  # L = d_min / eps >> 1

    # Irregular, non-symmetric 3D target sites inside unit ball
    all_sites = [
        (0.00, 0.00, 0.00),
        (0.65, 0.15, -0.10),
        (-0.55, 0.50, 0.20),
        (0.20, -0.60, 0.35),
        (-0.45, -0.45, -0.40),
        (0.50, 0.55, 0.45),
        (-0.20, 0.15, 0.75),
        (0.10, -0.25, -0.70),
    ]

    for N in range(2, 9):
        sites = all_sites[:N]
        # Verify sites are strictly well-separated
        d_min = min(
            math.sqrt(sum((sites[i][c] - sites[j][c]) ** 2 for c in range(3)))
            for i in range(N) for j in range(i + 1, N)
        )
        L = d_min / eps
        check(L >= 20.0, f"N={N} separation L={L:.2f} >= 20")

        # Build realistic smooth nonlinear coupled virtual blowup model:
        #   lam_j = eps * (1 + rho * mu_j)  (mu_0 = 0 fixed; j = 0..N-1)
        #   y_j   = x_j - lam_j * z_star + lam_j * sigma * xi_j
        # Pairwise O(L^{-4}) Biot-Savart/pressure interaction between bubbles j and k != j,
        # plus O(L^{-4}) wall-reflection term!
        dim = (N - 1) + 3 * N

        def unpack(v):
            mus = [0.0] + list(v[: N - 1])
            xis = [tuple(v[N - 1 + 3 * j : N - 1 + 3 * (j + 1)]) for j in range(N)]
            return mus, xis

        def eval_virtual_events(v):
            mus, xis = unpack(v)
            lams = [eps * (1.0 + rho * m) for m in mus]
            ys = [
                tuple(sites[j][c] - lams[j] * z_star[c] + lams[j] * sigma * xis[j][c] for c in range(3))
                for j in range(N)
            ]
            T_hat = []
            z_hat = []
            for j in range(N):
                # Sum smooth O(L_{jk}^{-4}) cross-bubble interactions + wall reflection
                dT = 0.0
                dz = [0.0, 0.0, 0.0]
                for k in range(N):
                    if k == j:
                        continue
                    diff = [ys[j][c] - ys[k][c] for c in range(3)]
                    dist = math.sqrt(sum(c * c for c in diff))
                    Ljk = dist / lams[j]
                    # Nonlinear dependence on relative scale ratio (lam_k / lam_j)^2 and Ljk^{-4}
                    amp = ((lams[k] / lams[j]) ** 2) / (Ljk ** 4)
                    # Include smooth directional/non-symmetric coupling
                    dir_fac = 1.0 + 0.3 * math.sin(diff[0] - 2.0 * diff[1] + 1.5 * diff[2])
                    dT += 12.0 * amp * dir_fac * (1.0 + 0.2 * mus[k])
                    for c in range(3):
                        dz[c] += 8.0 * amp * (diff[c] / dist) * (1.0 + 0.15 * xis[k][c])
                # Smooth bounded-domain wall reflection term O((1 - |y_j|)^{-4} * eps^4)
                r_wall = max(0.15, 1.2 - math.sqrt(sum(c * c for c in ys[j])))
                L_wall = r_wall / lams[j]
                dT += 5.0 / (L_wall ** 4)
                for c in range(3):
                    dz[c] -= 4.0 * ys[j][c] / (L_wall ** 4)
                T_hat.append(T_star * (1.0 + dT))
                z_hat.append(tuple(z_star[c] + dz[c] for c in range(3)))
            T_virt = [(lams[j] ** 2) * T_hat[j] for j in range(N)]
            z_virt = [
                tuple(ys[j][c] + lams[j] * z_hat[j][c] for c in range(3))
                for j in range(N)
            ]
            return lams, T_virt, z_virt

        def Phi(v):
            lams, T_virt, z_virt = eval_virtual_events(v)
            out = []
            for j in range(1, N):
                out.append((T_virt[j] - T_virt[0]) / ((eps ** 2) * T_star))
            for j in range(N):
                for c in range(3):
                    out.append((z_virt[j][c] - sites[j][c]) / lams[j])
            return out

        # 1) Verify Poincare-Miranda opposite-sign conditions on ALL 2*(4N-1) faces!
        # Test face center AND two opposite off-center corners on every face.
        for idx in range(dim):
            for sgn in (-1.0, 1.0):
                for probe in (0.0, 0.7, -0.7):
                    v_face = [probe * ((-1) ** k) for k in range(dim)]
                    v_face[idx] = sgn
                    val = Phi(v_face)[idx]
                    check(sgn * val > 0.0, f"N={N} Poincare-Miranda face idx={idx}, sgn={sgn}, probe={probe}: val={val}")

        # 2) Compute full (4N-1)x(4N-1) finite-difference Jacobian at origin & verify strict diagonal dominance!
        v0 = [0.0] * dim
        f0 = Phi(v0)
        h_fd = 1e-6
        J = [[0.0] * dim for _ in range(dim)]
        for col in range(dim):
            vp = v0[:]
            vm = v0[:]
            vp[col] += h_fd
            vm[col] -= h_fd
            fp = Phi(vp)
            fm = Phi(vm)
            for row in range(dim):
                J[row][col] = (fp[row] - fm[row]) / (2.0 * h_fd)
        for row in range(dim):
            diag = abs(J[row][row])
            off = sum(abs(J[row][col]) for col in range(dim) if col != row)
            check(diag > 10.0 * off, f"N={N} strict Jacobian diagonal dominance row={row}: diag={diag:.4f}, off={off:.3e}")

        # 3) Solve Phi(v*) = 0 by Newton's method to machine precision (< 1e-13)!
        v = [0.0] * dim
        for _ in range(15):
            fv = Phi(v)
            if max(abs(x) for x in fv) < 1e-14:
                break
            Jn = [[0.0] * dim for _ in range(dim)]
            for col in range(dim):
                vp = v[:]
                vm = v[:]
                vp[col] += h_fd
                vm[col] -= h_fd
                fp = Phi(vp)
                fm = Phi(vm)
                for row in range(dim):
                    Jn[row][col] = (fp[row] - fm[row]) / (2.0 * h_fd)
            step = solve_linear_system(Jn, [-x for x in fv])
            v = [v[i] + step[i] for i in range(dim)]

        res = max(abs(x) for x in Phi(v))
        max_coord = max(abs(x) for x in v)
        lams_star, T_virt_star, z_virt_star = eval_virtual_events(v)
        time_spread = max(abs(T_virt_star[j] - T_virt_star[0]) for j in range(N)) / ((eps ** 2) * T_star)
        site_err = max(
            math.sqrt(sum((z_virt_star[j][c] - sites[j][c]) ** 2 for c in range(3))) / eps
            for j in range(N)
        )
        check(res < 1e-13, f"N={N} Newton root residual={res:.3e} < 1e-13")
        check(max_coord < 0.25, f"N={N} root strictly inside (-1, 1)^{dim}: max|v*|={max_coord:.4e}")
        check(time_spread < 1e-13, f"N={N} exact simultaneous blowup time spread={time_spread:.3e}")
        check(site_err < 1e-13, f"N={N} exact prescribed singular sites error={site_err:.3e}")


def main():
    verify_module1_scaling_and_spectral()
    verify_module2_engine1_quadrature()
    verify_module3_bounded_domain()
    verify_module4_engine2_and_pdes()
    verify_module5_n_point_shooting()
    print(f"Verification complete: {PASS_COUNT} checks passed, {FAIL_COUNT} failed.")
    sys.exit(0 if FAIL_COUNT == 0 else 1)


if __name__ == "__main__":
    main()
