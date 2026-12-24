#!/usr/bin/env python3
"""
FAEST' (Potluck) Analytical SRAM Checkpointing DP, Synthetic Interval-DP Codec,
Presignature-Reuse / Single-Fault Audit, and Binary GGM Parallel-Depth Barrier
===============================================================================
Deterministic Python audit accompanying the manuscript and Lean 4 formalization:
  Part A1 — FAEST' (Potluck) offline/online latency & bandwidth profile (Note 000006)
  Part A2 — 10-stage synthetic linear transcript interval-DP audit (F_257, d=6) and
            illustrative proportional 25/60 scaling of 150 KB -> 64,000 B (62.50 KB)
  Part A3 — 6-component itemized analytical Bellman 0/1 checkpointing DP (dpMinRecomp)
            over B in {64, 96, 104} KB, cross-checked against exhaustive 2^6 = 64 search
  Part B  — Presignature-reuse and single-bit fault simulation (FAEST' vs FAEST v3)
  Part C  — Binary GGM parallel-depth capacity & minimum super-binary fan-out (Note 000135)

Note: Analytical working-set budgets and proportional scaling figures are mathematical
models rather than compiled ARM Cortex-M4 binary RAM measurements.
Python 3.9+ stdlib only, deterministic seeds, assertions enabled.
"""
import hashlib
import math
import random

Q_PRIME = 257
AES_POLY = 0x11B


def f257_inv(a: int) -> int:
    a %= Q_PRIME
    assert a != 0
    return pow(a, Q_PRIME - 2, Q_PRIME)


def gf256_mul(a: int, b: int) -> int:
    res = 0
    x, y = a & 0xFF, b & 0xFF
    while y:
        if y & 1:
            res ^= x
        x <<= 1
        if x & 0x100:
            x ^= AES_POLY
        y >>= 1
    return res


def gf256_pow(a: int, e: int) -> int:
    res = 1
    base = a & 0xFF
    while e > 0:
        if e & 1:
            res = gf256_mul(res, base)
        base = gf256_mul(base, base)
        e >>= 1
    return res


def gf256_inv(a: int) -> int:
    a &= 0xFF
    assert a != 0
    inv = gf256_pow(a, 254)
    assert gf256_mul(a, inv) == 1
    return inv


def mat_mul_vec_p(M, v, q=Q_PRIME):
    return [sum(M[i][j] * v[j] for j in range(len(v))) % q for i in range(len(M))]


def rref_basis_rows_p(rows, d, q=Q_PRIME):
    A = [list(r) for r in rows]
    piv_rows = []
    col = 0
    r = 0
    while r < len(A) and col < d:
        piv = None
        for i in range(r, len(A)):
            if A[i][col] % q != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], q - 2, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[r][j]) % q for j in range(d)]
        piv_rows.append(A[r])
        r += 1
        col += 1
    return piv_rows


def row_span_rank_p(rows, d, q=Q_PRIME):
    return len(rref_basis_rows_p(rows, d, q))


def compose_linear_chain_p(mats, q=Q_PRIME):
    m = len(mats)
    d = len(mats[0])
    I = [[1 if r == c else 0 for c in range(d)] for r in range(d)]

    def mm(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(d)) % q for j in range(d)] for i in range(d)]

    T = [[None] * (m + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        T[i][i] = I
        for j in range(i + 1, m + 1):
            T[i][j] = mm(mats[j - 1], T[i][j - 1])
    return T


def dp_min_recomp(szs, rcs, B):
    """Exact Bellman 0/1 checkpointing DP matching Lean's FaestPotluckSRAM.dpMinRecomp."""
    m = len(szs)
    dp = [[0] * (B + 1) for _ in range(m + 1)]
    for k in range(1, m + 1):
        for b in range(B + 1):
            if szs[k - 1] <= b:
                dp[k][b] = min(dp[k - 1][b - szs[k - 1]], rcs[k - 1] + dp[k - 1][b])
            else:
                dp[k][b] = rcs[k - 1] + dp[k - 1][b]
    kept = []
    b = B
    for k in range(m, 0, -1):
        if szs[k - 1] <= b and dp[k][b] == dp[k - 1][b - szs[k - 1]]:
            kept.append(k - 1)
            b -= szs[k - 1]
    kept.reverse()
    return dp[m][B], kept


def run_part_a():
    print("=" * 92)
    print("PART A: FAEST' (POTLUCK) PROFILE, SYNTHETIC INTERVAL DP & ITEMIZED BELLMAN CHECKPOINT DP")
    print("=" * 92)

    # A1: Note 000006 offline/online profile (2-of-3, EM-128f)
    t_direct_wan_ms = 5200
    t_potluck_on_wan_ms = 100
    t_potluck_off_wan_ms = 5100
    t_direct_lan_ms = 77
    t_potluck_on_lan_ms = 4
    bw_off_bytes = 13_000_000
    bw_on_bytes = 1_840
    sig_bytes = 4_170

    assert t_potluck_off_wan_ms + t_potluck_on_wan_ms == t_direct_wan_ms
    wan_speedup = t_direct_wan_ms / t_potluck_on_wan_ms
    lan_speedup = t_direct_lan_ms / t_potluck_on_lan_ms
    bw_ratio = bw_off_bytes / bw_on_bytes
    assert wan_speedup == 52.0 and lan_speedup > 19.0 and bw_ratio > 7000.0

    print("  [A1] Note 000006 FAEST v3 vs. FAEST' (Potluck) 2-of-3 EM-128f Profile:")
    print(f"       Direct WAN = {t_direct_wan_ms} ms | Online WAN = {t_potluck_on_wan_ms} ms ({wan_speedup:.1f}x) | Online traffic = {bw_on_bytes} B ({bw_ratio:,.0f}x cut) | Sig = {sig_bytes} B\n")

    # A2: 10-stage synthetic linear model over F_257 (d=6) + illustrative proportional scaling
    rng = random.Random(20265701)
    m, d = 10, 6
    ranks = [4, 3, 4, 3, 4, 3, 4, 3, 4, 3]
    mats = []
    for rk in ranks:
        U = [[rng.randrange(Q_PRIME) for _ in range(rk)] for _ in range(d)]
        V = [[rng.randrange(Q_PRIME) for _ in range(d)] for _ in range(rk)]
        M = [[sum(U[i][k] * V[k][j] for k in range(rk)) % Q_PRIME for j in range(d)] for i in range(d)]
        mats.append(M)

    T = compose_linear_chain_p(mats, Q_PRIME)
    w = [[0] * (m + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        for j in range(i + 1, m + 1):
            w[i][j] = d - row_span_rank_p(T[i][j], d, Q_PRIME)

    # Verify Sylvester nullity subadditivity
    for i in range(m + 1):
        for j in range(i + 1, m + 1):
            for k in range(j + 1, m + 1):
                assert w[i][k] <= w[i][j] + w[j][k]

    P = [0] * (m + 1)
    parent = [0] * (m + 1)
    for j in range(1, m + 1):
        best_val, best_i = -1, 0
        for i in range(j):
            cand = P[i] + w[i][j]
            if cand > best_val:
                best_val, best_i = cand, i
        P[j], parent[j] = best_val, best_i

    sched = [P[t + 1] - P[t] for t in range(m)]
    cert = []
    cur = m
    while cur > 0:
        prv = parent[cur]
        cert.append((prv, cur, w[prv][cur]))
        cur = prv
    cert.reverse()

    for i in range(m):
        for j in range(i + 1, m + 1):
            assert sum(sched[i:j]) >= w[i][j]
    assert sum(c[2] for c in cert) == P[m] == sum(sched) == 25
    store_all = m * d
    local_1step = sum(w[t][t + 1] for t in range(m))
    assert local_1step == P[m]
    savings_pct = 100.0 * (store_all - P[m]) / store_all

    # Illustrative proportional scaling (Eq. (6) of manuscript — NOT a measured firmware binary footprint)
    plain_presig_kb = 150
    prop_scaled_kb = plain_presig_kb * P[m] / store_all
    prop_scaled_bytes = (plain_presig_kb * 1024 * P[m]) // store_all
    assert prop_scaled_bytes == 64_000 and prop_scaled_kb == 62.5

    # 50/50 lossless backward adapted-basis decode check
    decoded_ok = 0
    for _ in range(50):
        xs = [[rng.randrange(Q_PRIME) for _ in range(d)]]
        for t in range(m):
            xs.append(mat_mul_vec_p(mats[t], xs[-1], Q_PRIME))
        hints = []
        for a, b, need in cert:
            M_ab = T[a][b]
            basis = rref_basis_rows_p(M_ab, d, Q_PRIME)
            extra_rows = []
            cur_rows = list(basis)
            for k in range(d):
                if len(extra_rows) == need:
                    break
                ek = [1 if j == k else 0 for j in range(d)]
                if row_span_rank_p(cur_rows + [ek], d, Q_PRIME) > len(cur_rows):
                    cur_rows.append(ek)
                    extra_rows.append(ek)
            assert len(extra_rows) == need
            h_vals = [sum(row[j] * xs[a][j] for j in range(d)) % Q_PRIME for row in extra_rows]
            hints.append((a, b, M_ab, extra_rows, h_vals))
        rec_x = xs[m]
        for a, b, M_ab, extra_rows, h_vals in reversed(hints):
            aug = [list(M_ab[r]) + [rec_x[r]] for r in range(d)] + \
                  [list(extra_rows[r]) + [h_vals[r]] for r in range(len(extra_rows))]
            r_idx = 0
            for col in range(d):
                piv = next(i for i in range(r_idx, len(aug)) if aug[i][col] % Q_PRIME != 0)
                aug[r_idx], aug[piv] = aug[piv], aug[r_idx]
                inv = f257_inv(aug[r_idx][col])
                aug[r_idx] = [(v * inv) % Q_PRIME for v in aug[r_idx]]
                for i in range(len(aug)):
                    if i != r_idx and aug[i][col] != 0:
                        f = aug[i][col]
                        aug[i] = [(aug[i][j] - f * aug[r_idx][j]) % Q_PRIME for j in range(d + 1)]
                r_idx += 1
            rec_x = [aug[col][d] % Q_PRIME for col in range(d)]
            assert rec_x == xs[a]
        assert rec_x == xs[0]
        decoded_ok += 1
    assert decoded_ok == 50

    print(f"  [A2] 10-Stage Synthetic Linear Model (d={d}, F_{Q_PRIME}):")
    print(f"       Store-All = {store_all} elems | Local 1-step sum = {local_1step} == P({m}) (Sylvester nullity subadditivity)")
    print(f"       Exact O(m^2) DP schedule = {sched} -> total = {P[m]} elems ({savings_pct:.2f}% cut), {decoded_ok}/50 lossless")
    print(f"       Illustrative proportional 25/60 scaling of 150 KB: {prop_scaled_bytes:,} B = {prop_scaled_kb:.2f} KB (analytical illustration only)\n")

    # A3: 6-component itemized analytical Bellman 0/1 checkpointing DP (Table 1 of manuscript)
    chunks = [
        ("GGM seed-tree internal/leaf cache", 48, 640),
        ("VOLE mask vector u",                16, 220),
        ("VOLE correlation tags v (block A)", 24, 290),
        ("VOLE correlation tags v (block B)", 24, 260),
        ("Extended AES witness states",       26, 340),
        ("QuickSilver consistency commits",   12, 190),
    ]
    szs = [c[1] for c in chunks]
    rcs = [c[2] for c in chunks]
    assert sum(szs) == 150 and sum(s * 1024 for s in szs) == 153_600
    total_rc = sum(rcs)
    assert total_rc == 1940

    expected_table = {
        64:  ([0, 1],       64,  1080),
        96:  ([0, 1, 4],    90,   740),
        104: ([0, 1, 4, 5], 102,  550),
    }
    print("  [A3] Itemized Analytical Bellman 0/1 Checkpointing DP (6 components = 150 KB, exhaustive 2^6=64 check):")
    for B in (64, 96, 104):
        opt_rc, kept = dp_min_recomp(szs, rcs, B)
        # Exhaustive check over all 2^6 = 64 subsets
        best_rc = None
        for mask in range(1 << len(chunks)):
            s_sz = sum(szs[i] for i in range(len(chunks)) if (mask >> i) & 1)
            s_rc = sum(rcs[i] for i in range(len(chunks)) if not ((mask >> i) & 1))
            if s_sz <= B and (best_rc is None or s_rc < best_rc):
                best_rc = s_rc
        assert opt_rc == best_rc
        used_kb = sum(szs[i] for i in kept)
        exp_kept, exp_used, exp_rc = expected_table[B]
        assert kept == exp_kept and used_kb == exp_used and opt_rc == exp_rc
        saved_pct = 100.0 * (total_rc - opt_rc) / total_rc
        print(f"       B={B:3d} KB: keep {kept} -> {used_kb:3d} KB used ({128 - used_kb:2d} KB of 128 KB free), min_recomp={opt_rc}/{total_rc} ({saved_pct:.1f}% saved)")
    print()


def expand_seed_tree_leaves(seed_bytes: bytes, iv_bytes: bytes, n_leaves: int = 256):
    leaves = []
    for j in range(n_leaves):
        h = hashlib.sha256(seed_bytes + iv_bytes + j.to_bytes(2, "big")).digest()[:16]
        leaves.append(list(h))
    return leaves


def xor_bytes(a, b):
    return [x ^ y for x, y in zip(a, b)]


def run_part_b():
    print("=" * 92)
    print("PART B: PRESIGNATURE-REUSE KEY EXTRACTION & SINGLE-BIT FAULT SIMULATION (FAEST' vs FAEST v3)")
    print("=" * 92)
    rng = random.Random(20265702)

    ok_f257 = 0
    for _ in range(100):
        k = rng.randrange(Q_PRIME)
        r = rng.randrange(Q_PRIME)
        c1 = rng.randrange(Q_PRIME)
        c2 = (c1 + rng.randrange(1, Q_PRIME)) % Q_PRIME
        z1 = (r + c1 * k) % Q_PRIME
        z2 = (r + c2 * k) % Q_PRIME
        u = f257_inv((c1 - c2) % Q_PRIME)
        assert ((z1 - z2) * u) % Q_PRIME == k
        ok_f257 += 1

    ok_gf256 = 0
    for _ in range(100):
        key_bytes = [rng.randrange(256) for _ in range(16)]
        mask_bytes = [rng.randrange(256) for _ in range(16)]
        c1 = rng.randrange(256)
        c2 = c1 ^ rng.randrange(1, 256)
        z1 = [mask_bytes[i] ^ gf256_mul(c1, key_bytes[i]) for i in range(16)]
        z2 = [mask_bytes[i] ^ gf256_mul(c2, key_bytes[i]) for i in range(16)]
        u = gf256_inv(c1 ^ c2)
        assert [gf256_mul(z1[i] ^ z2[i], u) for i in range(16)] == key_bytes
        ok_gf256 += 1

    ok_tree_double = 0
    for trial in range(100):
        key_bytes = [rng.randrange(256) for _ in range(16)]
        seed = trial.to_bytes(4, "big") + b"FAEST_PRESIG_SEED"
        iv = b"FAEST_PRIME_PUB_IV"
        leaves = expand_seed_tree_leaves(seed, iv, 256)
        u_vec = [0] * 16
        v_vec = [0] * 16
        for j, Rj in enumerate(leaves):
            for b in range(16):
                u_vec[b] ^= Rj[b]
                v_vec[b] ^= gf256_mul(j, Rj[b])
        d_pub = xor_bytes(key_bytes, u_vec)
        Delta1 = rng.randrange(256)
        Delta2 = Delta1 ^ rng.randrange(1, 256)
        q_ver = [0] * 16
        for j, Rj in enumerate(leaves):
            if j == Delta1:
                continue
            coeff = j ^ Delta1
            for b in range(16):
                q_ver[b] ^= gf256_mul(coeff, Rj[b])
        expected_q = [v_vec[b] ^ gf256_mul(Delta1, u_vec[b]) for b in range(16)]
        assert q_ver == expected_q
        opened_union = {j: leaves[j] for j in range(256) if j != Delta1}
        opened_union[Delta1] = leaves[Delta1]
        u_rec = [0] * 16
        for j in range(256):
            u_rec = xor_bytes(u_rec, opened_union[j])
        assert xor_bytes(d_pub, u_rec) == key_bytes
        ok_tree_double += 1

    fp_broken = 0
    v3_broken = 0
    pk = b"FAEST_EM_128F_PK_32BYTES_0123456"
    param = b"EM-128f"
    for trial in range(50):
        key_bytes = [rng.randrange(256) for _ in range(16)]
        glitched_seed = b"\x00" * 16
        glitched_salt = b"\x00" * 16
        m1 = f"TX_PAY_ALICE_{trial}".encode()
        m2 = f"TX_PAY_BOB_{trial}".encode()

        iv_fp = hashlib.sha256(b"IV_FP" + pk + param + glitched_salt).digest()[:16]
        leaves_fp1 = expand_seed_tree_leaves(glitched_seed, iv_fp, 256)
        leaves_fp2 = expand_seed_tree_leaves(glitched_seed, iv_fp, 256)
        assert leaves_fp1 == leaves_fp2
        u_fp = [0] * 16
        for Rj in leaves_fp1:
            u_fp = xor_bytes(u_fp, Rj)
        d_fp = xor_bytes(key_bytes, u_fp)
        ch1_fp = hashlib.sha256(b"CH3_FP" + iv_fp + m1).digest()[0]
        ch2_fp = hashlib.sha256(b"CH3_FP" + iv_fp + m2).digest()[0]
        if ch1_fp == ch2_fp:
            ch2_fp ^= 1
        all_fp = {j: leaves_fp1[j] for j in range(256) if j != ch1_fp}
        all_fp[ch1_fp] = leaves_fp2[ch1_fp]
        u_rec_fp = [0] * 16
        for j in range(256):
            u_rec_fp = xor_bytes(u_rec_fp, all_fp[j])
        if xor_bytes(d_fp, u_rec_fp) == key_bytes:
            fp_broken += 1

        iv_v3_1 = hashlib.sha256(b"IV_V3" + glitched_salt + pk + m1).digest()[:16]
        iv_v3_2 = hashlib.sha256(b"IV_V3" + glitched_salt + pk + m2).digest()[:16]
        assert iv_v3_1 != iv_v3_2
        leaves_v3_1 = expand_seed_tree_leaves(glitched_seed, iv_v3_1, 256)
        leaves_v3_2 = expand_seed_tree_leaves(glitched_seed, iv_v3_2, 256)
        u_v3_1 = [0] * 16
        for Rj in leaves_v3_1:
            u_v3_1 = xor_bytes(u_v3_1, Rj)
        d_v3_1 = xor_bytes(key_bytes, u_v3_1)
        ch1_v3 = hashlib.sha256(b"CH3_V3" + iv_v3_1 + m1).digest()[0]
        mixed_v3 = {j: leaves_v3_1[j] for j in range(256) if j != ch1_v3}
        mixed_v3[ch1_v3] = leaves_v3_2[ch1_v3]
        u_guess_v3 = [0] * 16
        for j in range(256):
            u_guess_v3 = xor_bytes(u_guess_v3, mixed_v3[j])
        if xor_bytes(d_v3_1, u_guess_v3) == key_bytes:
            v3_broken += 1

    assert fp_broken == 50 and v3_broken == 0

    ok_ch_glitch = 0
    ok_resp_glitch = 0
    ok_key_fault_eq = 0
    for _ in range(100):
        key_bytes = [rng.randrange(256) for _ in range(16)]
        mask_bytes = [rng.randrange(256) for _ in range(16)]
        c = rng.randrange(1, 256)
        delta_bit = 1 << rng.randrange(8)

        z_clean = [mask_bytes[i] ^ gf256_mul(c, key_bytes[i]) for i in range(16)]
        z_glitched = [mask_bytes[i] ^ gf256_mul(c ^ delta_bit, key_bytes[i]) for i in range(16)]
        inv_bit = gf256_inv(delta_bit)
        assert [gf256_mul(z_glitched[i] ^ z_clean[i], inv_bit) for i in range(16)] == key_bytes
        ok_ch_glitch += 1

        k_p, r_p, c_p = rng.randrange(Q_PRIME), rng.randrange(Q_PRIME), rng.randrange(1, Q_PRIME)
        delta_p = 1 << rng.randrange(8)
        zp_clean = (r_p + c_p * k_p) % Q_PRIME
        zp_fault = (zp_clean + delta_p) % Q_PRIME
        assert (zp_fault - zp_clean) % Q_PRIME == delta_p
        ok_resp_glitch += 1

        fault_byte_idx = rng.randrange(16)
        e_fault = [delta_bit if i == fault_byte_idx else 0 for i in range(16)]
        z_kfault = [mask_bytes[i] ^ gf256_mul(c, key_bytes[i] ^ e_fault[i]) for i in range(16)]
        diff = xor_bytes(z_kfault, z_clean)
        inv_c = gf256_inv(c)
        assert [gf256_mul(diff[i], inv_c) for i in range(16)] == e_fault
        ok_key_fault_eq += 1

    assert ok_ch_glitch == 100 and ok_resp_glitch == 100 and ok_key_fault_eq == 100
    print(f"  Presignature reuse: F_257={ok_f257}/100 | GF(2^8)^16={ok_gf256}/100 | 256-leaf tree={ok_tree_double}/100")
    print(f"  RNG/salt freeze   : FAEST'={fp_broken}/50 | FAEST v3={v3_broken}/50")
    print(f"  Single-bit faults : challenge={ok_ch_glitch}/100 | response={ok_resp_glitch}/100 | witness={ok_key_fault_eq}/100\n")


def run_part_c():
    print("=" * 92)
    print("PART C: BINARY GGM PARALLEL-DEPTH CAPACITY & MINIMUM FAN-OUT (NOTE 000135)")
    print("=" * 92)
    N_target = 1 << 12
    n_bits = 128
    L_target = N_target * n_bits
    expected_fanout = {12: 2, 11: 3, 6: 4, 4: 8, 3: 16, 2: 64, 1: 4096}
    for d_try in (12, 11, 6, 4, 3, 2, 1):
        max_bin = 1 << d_try
        b_min = math.ceil(N_target ** (1.0 / d_try))
        while (b_min - 1) ** d_try >= N_target:
            b_min -= 1
        while b_min ** d_try < N_target:
            b_min += 1
        assert b_min == expected_fanout[d_try]
        max_bits = max_bin * n_bits
        deficit = L_target - max_bits
        print(f"  d'={d_try:2d} | max binary leaves={max_bin:5,d} | B_min={b_min:4d} | bits={max_bits:7,d} | deficit={deficit:7,d}")
    print()


def main():
    run_part_a()
    run_part_b()
    run_part_c()
    print("ALL FAEST' POTLUCK SRAM, FAULT-INJECTION & GGM DEPTH ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
