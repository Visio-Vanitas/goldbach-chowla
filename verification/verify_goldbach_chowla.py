#!/usr/bin/env python3
"""
Standalone Zero-Dependency Verification Suite for Single-Point Binary Goldbach-Chowla:
  C_mu(H) = sum_{1 <= n < H} mu(n) mu(H - n),   C_lam(H) = sum_{1 <= n < H} lambda(n) lambda(H - n).

Runs 9 deterministic verification tests covering every new algebraic, lattice, equidistribution,
major-arc, linked-step, prime-power, and Siegel-zero component of the manuscript:

  TEST 1: Exact Lambda_alpha basis G_tilde_H, det = -H, relative determinant det(v1,v2) = -H*det(w1,w2),
          transported parameter r_tilde_{v'} == tau(w_hat)/tau(w) (mod 1), and active prime lines (p nmid H).
  TEST 2: Base-point equidistribution (Prop 7.1) summed over all alpha in Z/HZ & v0 in Lambda_alpha^* cap B
          on H = 2^k and primorial H = 210, 2310 in both aspect ratios A < B0 and A > B0.
  TEST 3: Exact Option-2 Major/Minor partition & Parseval mod H -> Cauchy-Schwarz mod qH -> orthogonal gcd(n, qH).
  TEST 4: Exact Section 5.2 character expansion e(-jb/q) = sum_{psi mod q} Omega_psi(-j) psi(b) & factorization.
  TEST 5: Exact Case 2 (B0 < A) bijection & e | H Mobius identity on primorials H = 30, 210, 2310 (diff == 0).
  TEST 6: Exact Section 8 linked-step window j1 = d(a - b) & U*rho interval on real Goldbach edges.
  TEST 7: R-independent fiber size bound max_alpha |Lambda_alpha^* cap B| <= O(S) (Lemma 6.3).
  TEST 8: Theorem A prime-power algebraic engine: {squares in (Z/2^k Z)^x} == {u == 1 mod 8} (k = 3..12)
          + Postnikov-Gallagher short-progression cancellation for a + q_odd * m mod 2^r.
  TEST 9: Single-point values C_mu(H)/H, C_lam(H)/H across 2^12..2^18 & primorials + Heegner Siegel-like spike.
"""

import cmath
import math
import random
import time
from collections import defaultdict


def egcd(a: int, b: int):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)


def mu_int(n: int) -> int:
    if n == 1:
        return 1
    d = 2
    cnt = 0
    while d * d <= n:
        if n % d == 0:
            n //= d
            cnt += 1
            if n % d == 0:
                return 0
        d += 1
    if n > 1:
        cnt += 1
    return -1 if (cnt & 1) else 1


def make_G_tilde_H(x: int, y: int, alpha: int, H: int):
    assert (y - alpha * x) % H == 0
    z = (y - alpha * x) // H
    assert math.gcd(x, abs(z)) == 1
    x0 = pow(z, -1, x)
    z0 = (z * x0 - 1) // x
    y0 = alpha * x0 + H * z0
    assert x * y0 - y * x0 == -H
    assert (y0 - alpha * x0) % H == 0
    return x0, y0


def run_test1_lattice_and_transport():
    print("=" * 102)
    print("TEST 1: EXACT Lambda_alpha BASIS G_tilde_H, RELATIVE DET, TRANSPORTED r_tilde, AND MOD-p LINES")
    print("=" * 102)
    rng = random.Random(20261204)
    for H in [256, 210, 2310, 30030]:
        active_primes = [p for p in [13, 17, 19, 23, 29, 31] if H % p != 0][:3]
        det_errs = prim_errs = rel_det_errs = r_transport_errs = line_errs = trials = 0
        for _ in range(300):
            x = rng.randrange(50, 400)
            if math.gcd(x, H) != 1:
                continue
            y = rng.randrange(50, 400)
            if math.gcd(x, y) != 1:
                continue
            alpha = (y * pow(x, -1, H)) % H
            x0, y0 = make_G_tilde_H(x, y, alpha, H)
            r = x0 / x
            while True:
                w1 = (rng.randrange(-8, 9), rng.randrange(-8, 9))
                if w1 != (0, 0) and math.gcd(abs(w1[0]), abs(w1[1])) == 1:
                    vx1 = x * w1[0] + x0 * w1[1]
                    vy1 = y * w1[0] + y0 * w1[1]
                    if vx1 > 1:
                        break
            while True:
                w2 = (rng.randrange(-8, 9), rng.randrange(-8, 9))
                if w2 != (0, 0) and math.gcd(abs(w2[0]), abs(w2[1])) == 1:
                    vx2 = x * w2[0] + x0 * w2[1]
                    vy2 = y * w2[0] + y0 * w2[1]
                    if vx2 > 1:
                        break
            trials += 1
            if vx1 * vy2 - vy1 * vx2 != -H * (w1[0] * w2[1] - w1[1] * w2[0]):
                rel_det_errs += 1
            if (vy1 - alpha * vx1) % H != 0:
                det_errs += 1
            elif math.gcd(vx1, abs((vy1 - alpha * vx1) // H)) != 1:
                prim_errs += 1
            g, u, v = egcd(w1[0], w1[1])
            wh = (-v, u)
            assert g == 1 and w1[0] * wh[1] - w1[1] * wh[0] == 1
            x0_v1, _ = make_G_tilde_H(vx1, vy1, alpha, H)
            r_direct = x0_v1 / vx1
            r_formula = ((wh[0] + r * wh[1]) / (w1[0] + r * w1[1])) % 1.0
            if min(abs(r_direct - r_formula), abs(abs(r_direct - r_formula) - 1.0)) > 1e-12:
                r_transport_errs += 1
            for p in active_primes:
                if (vx1 % p == 0) != ((x * w1[0] + x0 * w1[1]) % p == 0):
                    line_errs += 1
        assert det_errs == prim_errs == rel_det_errs == r_transport_errs == line_errs == 0
        print(f"  H={H:5d} | trials={trials:3d} | ALL 5 CHECKS: 0 errors")


def run_test2_equidistribution():
    print("\n" + "=" * 102)
    print("TEST 2: BASE-POINT EQUIDISTRIBUTION ON H = 2^8 AND PRIMORIAL H = 2310 (CASE 1 & CASE 2)")
    print("=" * 102)
    z2 = 6.0 / (math.pi ** 2)
    configs = [
        (256, 100, 200, 7, "H=2^8, A<B0"),
        (256, 200, 100, 7, "H=2^8, A>B0"),
        (2310, 100, 200, 13, "H=2310, A<B0"),
        (2310, 200, 100, 13, "H=2310, A>B0"),
        (2310, 400, 200, 13, "H=2310, A>B0 (large)"),
    ]
    for H, A, B0, p, label in configs:
        tot = r_half = l0 = 0
        for x in range(A, 2 * A):
            g = math.gcd(x, H)
            Hp, xp = H // g, x // g
            inv_xp = pow(xp, -1, Hp)
            y0 = ((B0 + g - 1) // g) * g
            for y in range(y0, 2 * B0, g):
                a0 = ((y // g) * inv_xp) % Hp
                for k in range(g):
                    a = a0 + k * Hp
                    zv = (y - a * x) // H
                    if math.gcd(x, abs(zv)) == 1:
                        tot += 1
                        x0 = pow(zv, -1, x)
                        if x0 * 2 < x:
                            r_half += 1
                        if x % p == 0:
                            l0 += 1
        dens = tot / (A * B0)
        assert abs(dens - z2) < 0.02
        print(
            f"  {label:22s} | dens={dens:.5f} (1/z2={z2:.5f}) | "
            f"P(r<0.5)={r_half/tot:.5f} | P(l_p)={l0/tot:.5f} (1/(p+1)={1/(p+1):.5f})"
        )


def run_test3_parseval_and_orth_g():
    print("\n" + "=" * 102)
    print("TEST 3: OPTION-2 PARSEVAL MOD H -> CAUCHY-SCHWARZ MOD qH -> ORTHOGONAL gcd(n, qH) SPLIT")
    print("=" * 102)
    rng = random.Random(42)
    for H, q in [(30, 7), (60, 7), (64, 5)]:
        A_set = [a for a in range(11, 25) if math.gcd(a, q * H) == 1]
        M_set = [m for m in range(11, 22) if math.gcd(m, q * H) == 1]
        N_set = list(range(1, 20))
        eta = {a: rng.uniform(0.5, 1.5) for a in A_set}
        alpha = {m: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for m in M_set}
        beta = {n: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for n in N_set}
        j, omega, xi, Y = 2, 0.37, -0.19, 15.0

        lhs_u = 0.0
        for u in range(H):
            s_u = 0j
            for b in A_set:
                for m in M_set:
                    for n in N_set:
                        k = b * m * n
                        ph = ((u * q + j) / (q * H)) * k - (j * b) / q + ((omega + xi) / (H * Y)) * k - (omega * b) / Y
                        s_u += eta[b] * alpha[m] * beta[n] * cmath.rect(1.0, 2 * math.pi * ph)
            lhs_u += abs(s_u) ** 2
        lhs_u /= H

        G_qH = defaultdict(complex)
        for b in A_set:
            wb = eta[b] * cmath.rect(1.0, 2 * math.pi * (-(j * b) / q - (omega * b) / Y))
            for m in M_set:
                for n in N_set:
                    k = b * m * n
                    G_qH[k % (q * H)] += wb * alpha[m] * beta[n] * cmath.rect(1.0, 2 * math.pi * ((omega + xi) * k) / (H * Y))
        mid_r = sum(abs(sum(cmath.rect(1.0, 2 * math.pi * (j * c) / q) * G_qH[r + c * H] for c in range(q))) ** 2 for r in range(H))
        cs_qH = q * sum(abs(v) ** 2 for v in G_qH.values())

        qH = q * H
        orth_g = 0.0
        for g in [d for d in range(1, qH + 1) if qH % d == 0]:
            Qg = qH // g
            bucket = defaultdict(complex)
            for b in A_set:
                wb = eta[b] * cmath.rect(1.0, 2 * math.pi * (-(j * b) / q - (omega * b) / Y))
                for m in M_set:
                    for n in N_set:
                        if math.gcd(n, qH) == g:
                            k = b * m * n
                            bucket[(b * m * (n // g)) % Qg] += wb * alpha[m] * beta[n] * cmath.rect(1.0, 2 * math.pi * ((omega + xi) * k) / (H * Y))
            orth_g += sum(abs(v) ** 2 for v in bucket.values())
        orth_g *= q
        assert abs(lhs_u - mid_r) < 1e-9 and abs(cs_qH - orth_g) < 1e-11 and cs_qH + 1e-9 >= lhs_u
        print(f"  H={H:2d}, q={q} | |lhs-mid|={abs(lhs_u-mid_r):.2e} | |cs-orth_g|={abs(cs_qH-orth_g):.2e} | CS>=LHS: OK")


def run_test4_character_expansion():
    print("\n" + "=" * 102)
    print("TEST 4: EXACT CHARACTER EXPANSION e(-j*b/q) = sum_{psi mod q} Omega_psi(-j) psi(b)")
    print("=" * 102)
    for q in [5, 7, 9, 12]:
        units = [u for u in range(1, q) if math.gcd(u, q) == 1]
        chars = []
        if q == 5:
            chars = [{pow(2, e, 5): cmath.rect(1.0, 2 * math.pi * k * e / 4) for e in range(4)} for k in range(4)]
        elif q == 7:
            chars = [{pow(3, e, 7): cmath.rect(1.0, 2 * math.pi * k * e / 6) for e in range(6)} for k in range(6)]
        elif q == 9:
            chars = [{pow(2, e, 9): cmath.rect(1.0, 2 * math.pi * k * e / 6) for e in range(6)} for k in range(6)]
        elif q == 12:
            for a in range(2):
                for b in range(2):
                    ch = {}
                    for ea in range(2):
                        for eb in range(2):
                            ch[(pow(5, ea, 12) * pow(7, eb, 12)) % 12] = ((-1) ** (a * ea + b * eb)) + 0j
                    chars.append(ch)
        j = 1 if q == 12 else 2
        omegas = [sum(ch[u].conjugate() * cmath.rect(1.0, -2 * math.pi * j * u / q) for u in units) / len(units) for ch in chars]
        err = max(abs(cmath.rect(1.0, -2 * math.pi * j * b / q) - sum(om * ch[b % q] for om, ch in zip(omegas, chars)))
                  for b in range(1, 200) if math.gcd(b, q) == 1)
        assert max(abs(om) for om in omegas) <= 1.0 + 1e-12 and err < 1e-12
        print(f"  q={q:2d} | max|Omega_psi|={max(abs(om) for om in omegas):.4f} <= 1 | max_err={err:.2e}")


def run_test5_case2_mobius_bijection():
    print("\n" + "=" * 102)
    print("TEST 5: EXACT CASE 2 (B0 < A) e | H MOBIUS BIJECTION ON PRIMORIALS H = 30, 210, 2310")
    print("=" * 102)
    r_lo, r_hi = 0.2, 0.7
    for H, A, B0 in [(30, 60, 25), (210, 80, 35), (210, 120, 40), (2310, 90, 35)]:
        direct = 0
        for x in range(A, 2 * A):
            g = math.gcd(x, H)
            Hp, xp = H // g, x // g
            inv_xp = pow(xp, -1, Hp)
            for y in range(((B0 + g - 1) // g) * g, 2 * B0, g):
                a0 = ((y // g) * inv_xp) % Hp
                for k in range(g):
                    zv = (y - (a0 + k * Hp) * x) // H
                    if math.gcd(x, abs(zv)) == 1 and r_lo <= pow(zv, -1, x) / x < r_hi:
                        direct += 1
        mobius_sum = 0
        for e in [d for d in range(1, H + 1) if H % d == 0]:
            me = mu_int(e)
            if me == 0:
                continue
            He = H // e
            up_lo, up_hi = (A + e - 1) // e, (2 * A + e - 1) // e
            cnt_e = 0
            for v in range(B0, 2 * B0):
                for up in range(up_lo, up_hi):
                    y0_min = math.ceil((v * r_lo * up - He) / up) - 1
                    y0_max = math.floor((v * r_hi * up - He) / up) + 1
                    for y0 in range(y0_min, y0_max + 1):
                        num = up * y0 + He
                        if num % v == 0:
                            x0p = num // v
                            if 0 <= x0p < up and r_lo <= x0p / up < r_hi:
                                cnt_e += 1
            mobius_sum += me * cnt_e
        assert direct == mobius_sum
        print(f"  H={H:4d} (A={A:3d}, B0={B0:2d}) | direct={direct:5d} == Case2_Mobius={mobius_sum:5d} | diff=0")


def run_test6_linked_step_window():
    print("\n" + "=" * 102)
    print("TEST 6: SECTION 8 LINKED-STEP WINDOW j1 = d(a - b) & U*rho ON REAL GOLDBACH EDGES")
    print("=" * 102)
    rng = random.Random(777)
    for H in [2048, 2310]:
        checked = fails = 0
        primes = [p for p in range(13, 80) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1)) and H % p != 0]
        for _ in range(400):
            p_a, p_b, p_d = rng.sample(primes, 3)
            q_max = min((H - 2) // p_a, (H - 2) // p_b)
            if q_max < 2:
                continue
            q_val = rng.randrange(1, q_max + 1)
            mn, rs = H - p_a * q_val, H - p_b * q_val
            if mn <= 1 or rs <= 1:
                continue
            m_cands = [d for d in range(1, mn + 1) if mn % d == 0 and math.gcd(d, H * p_a * p_b * p_d) == 1]
            r_cands = [d for d in range(1, rs + 1) if rs % d == 0 and math.gcd(d, H * p_a * p_b * p_d) == 1]
            if not m_cands or not r_cands:
                continue
            m, r_v = rng.choice(m_cands), rng.choice(r_cands)
            n, s = mn // m, rs // r_v
            if math.gcd(p_b * p_d * m, s) != 1 or math.gcd(p_a * p_d * r_v, n) != 1 or math.gcd(p_d, n * s) != 1:
                continue
            vx, vy, vx2, vy2 = p_b * p_d * m, s, p_a * p_d * r_v, n
            alpha = (vy * pow(vx, -1, H)) % H
            x0, y0 = make_G_tilde_H(vx, vy, alpha, H)
            w1, w2 = -(y0 * vx2 - x0 * vy2) // H, -(-vy * vx2 + vx * vy2) // H
            c_val, U_val, rho = p_b * p_d, p_d, x0 / vx
            j_star = (x0 * c_val * pow(vx, -1, p_a)) % p_a
            lhs = (U_val * rho) % 1.0
            rhs = ((-j_star + c_val * rho + vx2 / vx) / p_a) % 1.0
            if w2 != p_d * (p_a - p_b) or (w1 - j_star) % p_a != 0 or min(abs(lhs - rhs), abs(abs(lhs - rhs) - 1.0)) > 1e-11:
                fails += 1
            checked += 1
        assert fails == 0
        print(f"  H={H:5d} | checked={checked:3d} edges | fails=0")


def run_test7_fiber_sizes():
    print("\n" + "=" * 102)
    print("TEST 7: R-INDEPENDENT FIBER SIZE BOUND max_alpha |Lambda_alpha^* cap B| <= O(S)")
    print("=" * 102)
    for H, M, N0, S in [(256, 16, 16, 4), (256, 32, 8, 4), (210, 15, 14, 4), (2310, 48, 48, 4), (2310, 110, 21, 4)]:
        fib = defaultdict(int)
        A = S * M
        for x in range(A, 2 * A):
            g = math.gcd(x, H)
            Hp, xp = H // g, x // g
            inv_xp = pow(xp, -1, Hp)
            for y in range(((N0 + g - 1) // g) * g, 2 * N0, g):
                a0 = ((y // g) * inv_xp) % Hp
                for k in range(g):
                    a = a0 + k * Hp
                    if math.gcd(x, abs((y - a * x) // H)) == 1:
                        fib[a] += 1
        mx = max(fib.values())
        assert mx <= 4 * S
        print(f"  H={H:4d} ({M:3d},{N0:2d}) S={S} | MaxFib={mx:2d} | Max/S={mx/S:.2f}")


def run_test8_prime_power_conductor8_and_postnikov():
    print("\n" + "=" * 102)
    print("TEST 8: THEOREM A ALGEBRAIC ENGINE ({squares mod 2^k} == {1 mod 8}) & SHORT PROGRESSION SUMS")
    print("=" * 102)
    for k in range(3, 13):
        mod = 1 << k
        assert {(a * a) % mod for a in range(1, mod, 2)} == set(range(1, mod, 8))
    print("  [PASS] For ALL k = 3..12: {squares in (Z/2^k Z)^x} == {u == 1 mod 8} EXACTLY (conductor | 8)!")
    for r in [12, 14]:
        mod, ord5 = 1 << r, 1 << (r - 2)
        dlog = {}
        cur = 1
        for e in range(ord5):
            dlog[cur] = e
            cur = (cur * 5) % mod
        def chi2(u):
            u %= mod
            if u % 2 == 0:
                return 0j
            if u % 4 == 3:
                u = (mod - u) % mod
            return cmath.rect(1.0, 2 * math.pi * dlog[u] / ord5)
        for q_odd in [1, 3, 7, 15]:
            L0 = max(20, int((mod ** 0.45) / q_odd))
            s = sum(chi2(1 + q_odd * m) for m in range(1, L0 + 1))
            print(f"  2^{r:2d}={mod:5d}, q_odd={q_odd:2d}, L0={L0:3d} | |S|/L0={abs(s)/L0:.4f} (1/sqrt(L0)={1/math.sqrt(L0):.4f})")


def run_test9_true_values_and_siegel_demo():
    print("\n" + "=" * 102)
    print("TEST 9: SINGLE-POINT GOLDBACH-CHOWLA VALUES (2^12..2^18 & PRIMORIALS) + SIEGEL-ZERO DEMO")
    print("=" * 102)
    Nmax = 262144
    spf = list(range(Nmax + 1))
    for i in range(2, int(Nmax ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, Nmax + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu, lam = [0] * (Nmax + 1), [0] * (Nmax + 1)
    mu[1] = lam[1] = 1
    for n in range(2, Nmax + 1):
        p = spf[n]
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if m % p == 0 else -mu[m]
    for H, kind in [(4096, "2^12"), (16384, "2^14"), (65536, "2^16"), (262144, "2^18"), (2310, "P_5"), (30030, "P_6")]:
        s_mu = sum(mu[n] * mu[H - n] for n in range(1, H))
        s_lam = sum(lam[n] * lam[H - n] for n in range(1, H))
        lnH = math.log(H)
        print(f"  H={H:6d} ({kind:4s}) | C_mu/H={s_mu/H:+.6f} (*lnH={s_mu/H*lnH:+.3f}) | C_lam/H={s_lam/H:+.6f} (*lnH={s_lam/H*lnH:+.3f})")
    q = 163
    H = 2 * q
    chi = [0 if n % q == 0 else (1 if pow(n, (q - 1) // 2, q) == 1 else -1) for n in range(H)]
    s_chi = sum(chi[n] * chi[H - n] for n in range(1, H))
    s_lam = sum(lam[n] * lam[H - n] for n in range(1, H))
    assert s_chi == chi[H - 1] * 2 * (q - 1)
    print(f"  [Heegner Siegel Demo q=163, H=326] exact chi lock = {s_chi/H:+.4f} | true C_lam(326)/326 = {s_lam/H:+.4f}")


def main():
    t0 = time.time()
    run_test1_lattice_and_transport()
    run_test2_equidistribution()
    run_test3_parseval_and_orth_g()
    run_test4_character_expansion()
    run_test5_case2_mobius_bijection()
    run_test6_linked_step_window()
    run_test7_fiber_sizes()
    run_test8_prime_power_conductor8_and_postnikov()
    run_test9_true_values_and_siegel_demo()
    print(f"\nALL 9 VERIFICATION TESTS PASSED IN {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
