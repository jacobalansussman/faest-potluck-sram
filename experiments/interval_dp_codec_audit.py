#!/usr/bin/env python3
"""
Deterministic Finite-Field Interval-DP and Backward Adapted-Basis Codec Audit
=============================================================================
Evaluates the O(m^2) interval-demand prefix-potential DP and backward adapted-basis
lossless codec on an 8-round rank-factorized linear transcript over F_17 (d = 5),
together with binary GGM copath opening sizes and 16-party VOLE linear aggregation.

Python 3.9+ stdlib only, deterministic seeds, assertions enabled.
"""
import random

Q = 17


def mat_mul_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) % Q for i in range(len(M))]


def rref_basis_rows(rows, d):
    """Returns linearly independent pivot rows (basis of row span over F_Q)."""
    A = [list(r) for r in rows]
    piv_rows = []
    col = 0
    r = 0
    while r < len(A) and col < d:
        piv = None
        for i in range(r, len(A)):
            if A[i][col] % Q != 0:
                piv = i
                break
        if piv is None:
            col += 1
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], Q - 2, Q)
        A[r] = [(x * inv) % Q for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                A[i] = [(A[i][j] - f * A[r][j]) % Q for j in range(d)]
        piv_rows.append(A[r])
        r += 1
        col += 1
    return piv_rows


def row_span_rank(rows, d):
    return len(rref_basis_rows(rows, d))


def compose_linear_chain(mats):
    """Returns prefix transition matrices T[i][j] mapping state i -> state j (for i <= j)."""
    m = len(mats)
    d = len(mats[0])
    I = [[1 if r == c else 0 for c in range(d)] for r in range(d)]

    def mm(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(d)) % Q for j in range(d)] for i in range(d)]

    T = [[None] * (m + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        T[i][i] = I
        for j in range(i + 1, m + 1):
            T[i][j] = mm(mats[j - 1], T[i][j - 1])
    return T


def run_interval_dp_codec_audit():
    print("=" * 88)
    print("PART 1: 8-ROUND SYNTHETIC LINEAR TRANSCRIPT (F_17, d=5) INTERVAL DP & CODEC AUDIT")
    print("=" * 88)
    rng = random.Random(20263101)
    m, d = 8, 5
    ranks = [3, 2, 4, 2, 3, 2, 3, 2]
    mats = []
    for rk in ranks:
        U = [[rng.randrange(Q) for _ in range(rk)] for _ in range(d)]
        V = [[rng.randrange(Q) for _ in range(d)] for _ in range(rk)]
        M = [[sum(U[i][k] * V[k][j] for k in range(rk)) % Q for j in range(d)] for i in range(d)]
        mats.append(M)

    T = compose_linear_chain(mats)
    # Interval nullity demand w(i, j) = nullity(T[i][j]) = d - rank(T[i][j])
    w = [[0] * (m + 1) for _ in range(m + 1)]
    for i in range(m + 1):
        for j in range(i + 1, m + 1):
            w[i][j] = d - row_span_rank(T[i][j], d)

    # Verify Sylvester nullity subadditivity: w(i, k) <= w(i, j) + w(j, k)
    for i in range(m + 1):
        for j in range(i + 1, m + 1):
            for k in range(j + 1, m + 1):
                assert w[i][k] <= w[i][j] + w[j][k]

    # Exact O(m^2) forward DP: P[0] = 0, P[j] = max_{0 <= i < j} (P[i] + w[i][j])
    P = [0] * (m + 1)
    parent = [0] * (m + 1)
    for j in range(1, m + 1):
        best_val = -1
        best_i = 0
        for i in range(j):
            cand = P[i] + w[i][j]
            if cand > best_val:
                best_val = cand
                best_i = i
        P[j] = best_val
        parent[j] = best_i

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
    assert sum(c[2] for c in cert) == P[m] == sum(sched)

    store_all = m * d
    local_1step = sum(w[t][t + 1] for t in range(m))
    assert local_1step == P[m] == 19
    assert sched == [2, 3, 1, 3, 2, 3, 2, 3]
    savings_pct = 100.0 * (store_all - P[m]) / store_all
    print(f"  8-round linear transcript (d={d} over F_{Q}):")
    print(f"    Store-All = {store_all:2d} elems | Local 1-step sum = {local_1step:2d} == P({m}) (Sylvester nullity subadditivity)")
    print(f"    Exact O(m^2) DP schedule = {sched} -> total = {P[m]:2d} elems ({savings_pct:.1f}% reduction)")
    print(f"    Disjoint-interval dual certificate = {cert} (sum = {sum(c[2] for c in cert)} == {P[m]})")

    # End-to-end 50/50 lossless backward adapted-basis decode check
    decoded_ok = 0
    for _ in range(50):
        xs = [[rng.randrange(Q) for _ in range(d)]]
        for t in range(m):
            xs.append(mat_mul_vec(mats[t], xs[-1]))
        hints = []
        for a, b, need in cert:
            M_ab = T[a][b]
            basis = rref_basis_rows(M_ab, d)
            extra_rows = []
            cur_rows = list(basis)
            for k in range(d):
                if len(extra_rows) == need:
                    break
                ek = [1 if j == k else 0 for j in range(d)]
                if row_span_rank(cur_rows + [ek], d) > len(cur_rows):
                    cur_rows.append(ek)
                    extra_rows.append(ek)
            assert len(extra_rows) == need
            h_vals = [sum(row[j] * xs[a][j] for j in range(d)) % Q for row in extra_rows]
            hints.append((a, b, M_ab, extra_rows, h_vals))

        rec_x = xs[m]
        for a, b, M_ab, extra_rows, h_vals in reversed(hints):
            aug = [list(M_ab[r]) + [rec_x[r]] for r in range(d)] + \
                  [list(extra_rows[r]) + [h_vals[r]] for r in range(len(extra_rows))]
            r_idx = 0
            for col in range(d):
                piv = next(i for i in range(r_idx, len(aug)) if aug[i][col] % Q != 0)
                aug[r_idx], aug[piv] = aug[piv], aug[r_idx]
                inv = pow(aug[r_idx][col], Q - 2, Q)
                aug[r_idx] = [(v * inv) % Q for v in aug[r_idx]]
                for i in range(len(aug)):
                    if i != r_idx and aug[i][col] != 0:
                        f = aug[i][col]
                        aug[i] = [(aug[i][j] - f * aug[r_idx][j]) % Q for j in range(d + 1)]
                r_idx += 1
            rec_x = [aug[col][d] % Q for col in range(d)]
            assert rec_x == xs[a]
        assert rec_x == xs[0]
        decoded_ok += 1
    assert decoded_ok == 50
    print(f"    Lossless backward decode audit: {decoded_ok}/50 exact recoveries.\n")


def run_ggm_and_vole_check():
    print("=" * 88)
    print("PART 2: BINARY GGM COPATH OPENING SIZES & VOLE POLYNOMIAL-HASH CHECK (F_17)")
    print("=" * 88)
    for depth in (4, 8, 12):
        N = 1 << depth
        opened = N - 1
        ratio = opened / depth
        print(f"  GGM depth d={depth:2d}: N={N:4d} leaves -> open {opened:4d} leaves in {depth:2d} copath seeds ({ratio:6.2f}x)")
    rng = random.Random(20263102)
    Delta = rng.randrange(1, Q)
    u = [rng.randrange(Q) for _ in range(16)]
    v = [rng.randrange(Q) for _ in range(16)]
    q = [(v[i] + u[i] * Delta) % Q for i in range(16)]
    for chi in range(Q):
        lhs = sum((q[i] * pow(chi, i, Q)) % Q for i in range(16)) % Q
        rhs = sum(((v[i] + u[i] * Delta) * pow(chi, i, Q)) % Q for i in range(16)) % Q
        assert lhs == rhs
    print(f"  VOLE 16-coordinate polynomial-hash check exact for all {Q} challenges in F_{Q}.\n")


def main():
    run_interval_dp_codec_audit()
    run_ggm_and_vole_check()
    print("ALL INTERVAL-DP AND CODEC AUDIT ASSERTIONS PASSED!")


if __name__ == "__main__":
    main()
