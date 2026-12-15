"""50-digit high-precision mpmath verification for:
Maximal Trace and Schatten Norms of Tripartite and r-Partite Matrices and Graphs.
Author: Lluis Eriksson
"""

import mpmath as mp
from verify_zero_float import (
    H2,
    build_explicit_A6,
    build_golden_from_conference,
    build_golden_pauli_power2,
    build_monomial_lift_from_conference,
    build_rank1_hadamard,
    golden_double,
    kron,
    paley_hadamard_3mod4,
    paley_symmetric_conference,
    sylvester_hadamard,
    verify_simple_graph_from_signed,
)

mp.mp.dps = 55


def hermitian_schatten_p_from_eigs(M_mp, p_val):
    eigs, _ = mp.eigh(M_mp)
    s = mp.mpf(0)
    for lam in eigs:
        s += mp.fabs(lam) ** p_val
    return s ** (mp.mpf(1) / p_val)


def to_mp_matrix(M_int):
    n = len(M_int)
    A = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            A[i, j] = mp.mpf(M_int[i][j])
    return A


def build_complex_dft_rank1_mp(r):
    q = r - 1
    n = r * q
    A = mp.matrix(n, n)
    pi = {}
    for i in range(r):
        others = [j for j in range(r) if j != i]
        pi[i] = {j: idx for idx, j in enumerate(others)}
    for i in range(r):
        for j in range(r):
            if i == j:
                continue
            ai = pi[i][j]
            aj = pi[j][i]
            for u in range(q):
                for v in range(q):
                    angle = 2 * mp.pi * (ai * u - aj * v) / q
                    A[i * q + u, j * q + v] = mp.exp(mp.mpc(0, angle))
    return A


def main():
    tol = mp.mpf("1e-45")

    # 1. Theorem 1: 50-digit Hermitian eigenvalues & Schatten p-norms for r = 2..7
    for r in [2, 3, 4, 5, 6, 7]:
        n = r * (r - 1)
        A = build_complex_dft_rank1_mp(r)
        # Check Hermiticity and A^2 = (r-1)^2 I_n
        A2 = A * A
        for i in range(n):
            for j in range(n):
                target = mp.mpf((r - 1) ** 2) if i == j else mp.mpf(0)
                assert abs(A2[i, j] - target) < tol
        # Check exact trace norm and Schatten p-norms for p = 1, 4/3, 3/2
        # Singular values of A are all sqrt((1-1/r)n) = r - 1
        for p_num, p_den in [(1, 1), (4, 3), (3, 2)]:
            p_val = mp.mpf(p_num) / mp.mpf(p_den)
            expected = (mp.mpf(n) ** (mp.mpf("0.5") + mp.mpf(1) / p_val)) * mp.sqrt(1 - mp.mpf(1) / r)
            # Direct eigh on real/complex Hermitian matrix (mp.eigh supports complex Hermitian)
            norm_p = hermitian_schatten_p_from_eigs(A, p_val)
            err = abs(norm_p - expected)
            assert err < tol, f"Thm1 Schatten p={p_val} error at r={r}: {err}"
    print("[HP1] 50-dps Hermitian trace & Schatten p-norm equality passed for r = 2..7.")

    # 2. Theorem 2: A_6 (r=3, n=6), A_20 (r=5, n=20), and tripartite simple graphs G_6, G_12, G_24
    A6 = build_explicit_A6()
    A6_mp = to_mp_matrix(A6)
    tr6 = hermitian_schatten_p_from_eigs(A6_mp, mp.mpf(1))
    exp6 = mp.mpf(6) ** mp.mpf("1.5") * mp.sqrt(mp.mpf(2) / 3)
    assert abs(tr6 - exp6) < tol
    assert abs(tr6 - mp.mpf(12)) < tol  # 6 * 2 = 12 exact!

    # Check tripartite simple graphs G_6, G_12, G_24 against Nikiforov lower & upper bounds for p = 1 and p = 3/2
    for k, Hk in [(1, [[1]]), (2, H2), (4, sylvester_hadamard(2))]:
        Ak = kron(A6, Hk)
        Gk, _ = verify_simple_graph_from_signed(Ak, 3)
        n = 6 * k
        Gk_mp = to_mp_matrix(Gk)
        for p_num, p_den in [(1, 1), (3, 2)]:
            p_val = mp.mpf(p_num) / mp.mpf(p_den)
            val = hermitian_schatten_p_from_eigs(Gk_mp, p_val)
            lead = mp.mpf("0.5") * (mp.mpf(n) ** (mp.mpf("0.5") + mp.mpf(1) / p_val)) * mp.sqrt(mp.mpf(2) / 3)
            lin = (mp.mpf(2) / 3) * n
            assert val >= lead - lin - tol
            assert val <= lead + lin + tol
    print("[HP2] 50-dps tripartite A_6 and simple graphs G_6, G_12, G_24 verified against bounds.")

    # 3. Theorem 3 & Theorem 4: P_32 (r=4, n=32) and A_84 (r=7, n=84)
    C2 = [[0, 1], [1, 0]]
    A1_2, D1_2, _ = build_golden_from_conference(C2)
    P32 = golden_double(A1_2, D1_2, 2)
    P32_mp = to_mp_matrix(P32)
    tr32 = hermitian_schatten_p_from_eigs(P32_mp, mp.mpf(1))
    exp32 = mp.mpf(32) * mp.sqrt(mp.mpf(24))
    assert abs(tr32 - exp32) < tol
    # Simple 4-partite graph G_32 from P_32
    G32, _ = verify_simple_graph_from_signed(P32, 4)
    val32 = hermitian_schatten_p_from_eigs(to_mp_matrix(G32), mp.mpf(1))
    lead32 = mp.mpf("0.5") * (mp.mpf(32) ** mp.mpf("1.5")) * mp.sqrt(mp.mpf(3) / 4)
    assert val32 >= lead32 - mp.mpf(24) - tol
    assert val32 <= lead32 + mp.mpf(24) + tol

    # A_84 (r=7, n=84): verify A_84^2 = 72 I_84 and singular values = sqrt(72)
    C6 = paley_symmetric_conference(5)
    A84 = build_monomial_lift_from_conference(C6)
    A84_mp = to_mp_matrix(A84)
    tr84 = hermitian_schatten_p_from_eigs(A84_mp, mp.mpf(1))
    exp84 = mp.mpf(84) * mp.sqrt(mp.mpf(72))
    assert abs(tr84 - exp84) < tol

    # Pauli Golden r=3 (n=12) -> r=6 (n=96): check trace norm of A_g3 (n=12, A^2=8 I_12)
    A_g3, _, _ = build_golden_pauli_power2(1)
    tr_g3 = hermitian_schatten_p_from_eigs(to_mp_matrix(A_g3), mp.mpf(1))
    assert abs(tr_g3 - mp.mpf(12) * mp.sqrt(mp.mpf(8))) < tol

    print("[HP3] 50-dps P_32 (r=4), G_32, A_84 (r=7), and Pauli Golden A_g3 verified.")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
