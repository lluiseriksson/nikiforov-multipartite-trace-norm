"""Exact zero-float integer/polynomial verifier for:
Maximal Trace and Schatten Norms of Tripartite and r-Partite Matrices and Graphs.
Author: Lluis Eriksson

AST invariant: zero float literals, zero float() calls, zero floating-point imports.
"""

import ast
from itertools import product
from pathlib import Path


# ---------------------------------------------------------------------------
# Pure-integer linear algebra helpers
# ---------------------------------------------------------------------------

def zeros(r, c):
    return [[0] * c for _ in range(r)]


def eye(n, scale=1):
    return [[scale if i == j else 0 for j in range(n)] for i in range(n)]


def transpose(M):
    r = len(M)
    c = len(M[0])
    return [[M[i][j] for i in range(r)] for j in range(c)]


def matmul(A, B):
    m = len(A)
    k = len(A[0])
    n = len(B[0])
    BT = transpose(B)
    out = zeros(m, n)
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for j in range(n):
            Bj = BT[j]
            s = 0
            for t in range(k):
                s += Ai[t] * Bj[t]
            oi[j] = s
    return out


def matadd(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def matneg(A):
    return [[-x for x in row] for row in A]


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            a = A[i][j]
            if a == 0:
                continue
            r0 = i * rb
            c0 = j * cb
            for u in range(rb):
                Bu = B[u]
                ou = out[r0 + u]
                for v in range(cb):
                    ou[c0 + v] = a * Bu[v]
    return out


def is_symmetric(A):
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    return True


def is_r_partite_pm1(A, r):
    n = len(A)
    if n % r != 0:
        return False
    m = n // r
    for bi in range(r):
        for bj in range(r):
            r0, c0 = bi * m, bj * m
            for u in range(m):
                row = A[r0 + u]
                if bi == bj:
                    for v in range(m):
                        if row[c0 + v] != 0:
                            return False
                else:
                    for v in range(m):
                        val = row[c0 + v]
                        if val != 1 and val != -1:
                            return False
    return True


def verify_real_symmetric_equality(A, r):
    n = len(A)
    assert n % r == 0, f"r={r} must divide n={n}"
    m = n // r
    assert is_symmetric(A), f"Matrix of order {n} is not symmetric"
    assert is_r_partite_pm1(A, r), f"Matrix of order {n} is not r-partite (+-1) for r={r}"
    A2 = matmul(A, A)
    target = eye(n, (r - 1) * m)
    assert A2 == target, f"A^2 != {(r - 1) * m} I_{n}"
    return True


# ---------------------------------------------------------------------------
# Standard building blocks (Sylvester Hadamard, Paley Hadamard & Conference)
# ---------------------------------------------------------------------------

H2 = [[1, 1], [1, -1]]
B2 = [[1, -1], [-1, -1]]
I2 = [[1, 0], [0, 1]]
J2_SKEW = [[0, 1], [-1, 0]]
X2 = [[0, 1], [1, 0]]
Z2 = [[1, 0], [0, -1]]


def sylvester_hadamard(t):
    M = [[1]]
    for _ in range(t):
        M = kron(M, H2)
    return M


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def paley_symmetric_conference(p):
    """Real symmetric conference matrix of order p+1 for prime p == 1 (mod 4)."""
    assert p % 4 == 1
    n = p + 1
    C = zeros(n, n)
    for i in range(1, n):
        C[0][i] = 1
        C[i][0] = 1
    for i in range(p):
        for j in range(p):
            C[i + 1][j + 1] = legendre(i - j, p)
    assert is_symmetric(C)
    assert matmul(C, C) == eye(n, p)
    return C


def paley_skew_conference(p):
    """Real skew-symmetric conference matrix of order p+1 for prime p == 3 (mod 4)."""
    assert p % 4 == 3
    n = p + 1
    C = zeros(n, n)
    for i in range(1, n):
        C[0][i] = 1
        C[i][0] = -1
    for i in range(p):
        for j in range(p):
            C[i + 1][j + 1] = legendre(i - j, p)
    assert transpose(C) == matneg(C)
    assert matmul(transpose(C), C) == eye(n, p)
    return C


def paley_hadamard_3mod4(p):
    """Real Hadamard matrix of order p+1 for prime p == 3 (mod 4)."""
    C = paley_skew_conference(p)
    H = matadd(eye(p + 1, 1), C)
    assert matmul(transpose(H), H) == eye(p + 1, p + 1)
    return H


# ---------------------------------------------------------------------------
# Theorem 1: Complex Hermitian Rank-1 DFT Construction (exact in Z[x]/(x^q - 1))
# ---------------------------------------------------------------------------

def verify_theorem1_cyclotomic(r):
    """Verify A* = A and A^2 == (r-1)^2 I_{r(r-1)} in Z[zeta_q] for q = r-1.
    Elements of Z[x]/(x^q - 1) are represented as length-q integer tuples.
    Equality in Z[zeta_q] holds whenever every residue polynomial modulo (x^q - 1)
    has all coefficients equal (i.e. is a multiple of 1 + x + ... + x^{q-1} = 0).
    """
    q = r - 1
    n = r * q

    def poly_zero():
        return [0] * q

    def poly_monomial(exp):
        v = [0] * q
        v[exp % q] = 1
        return v

    def poly_conj(p):
        # conj(x^k) = x^{-k mod q}
        out = [0] * q
        for k in range(q):
            out[(-k) % q] += p[k]
        return out

    def poly_mul(p, s):
        out = [0] * q
        for i in range(q):
            pi = p[i]
            if pi == 0:
                continue
            for j in range(q):
                sj = s[j]
                if sj != 0:
                    out[(i + j) % q] += pi * sj
        return out

    def poly_add(p, s):
        return [p[i] + s[i] for i in range(q)]

    def poly_divmod_monic(num, den):
        # Exact integer polynomial division by monic polynomial den (low-degree first)
        rem = list(num)
        while len(rem) > 0 and rem[-1] == 0:
            rem.pop()
        deg_d = len(den) - 1
        assert den[-1] == 1
        q_poly = [0] * max(0, len(rem) - deg_d)
        while len(rem) - 1 >= deg_d:
            shift = len(rem) - 1 - deg_d
            coeff = rem[-1]
            q_poly[shift] = coeff
            for k in range(deg_d + 1):
                rem[shift + k] -= coeff * den[k]
            while len(rem) > 0 and rem[-1] == 0:
                rem.pop()
        return q_poly, rem

    # Build exact q-th cyclotomic polynomial Phi_q(x) in Z[x]
    phi_cache = {}
    def cyclotomic(m):
        if m in phi_cache:
            return phi_cache[m]
        # x^m - 1
        poly = [-1] + [0] * (m - 1) + [1]
        for d in range(1, m):
            if m % d == 0:
                poly, rem = poly_divmod_monic(poly, cyclotomic(d))
                assert rem == []
        phi_cache[m] = poly
        return poly

    phi_q = cyclotomic(q)

    def is_zero_at_zeta(p):
        # Exact zero test in Z[zeta_q] = Z[x] / (Phi_q(x))
        _, rem = poly_divmod_monic(p, phi_q)
        return rem == []

    # Bijections pi_i : [r] \ {i} -> [q]
    pi = {}
    for i in range(r):
        others = [j for j in range(r) if j != i]
        pi[i] = {j: idx for idx, j in enumerate(others)}

    # Build A of order r*q: B_{ij}[u, v] = zeta^{pi_i(j)*u - pi_j(i)*v}
    A = [[poly_zero() for _ in range(n)] for _ in range(n)]
    for i in range(r):
        for j in range(r):
            if i == j:
                continue
            ai = pi[i][j]
            aj = pi[j][i]
            for u in range(q):
                for v in range(q):
                    A[i * q + u][j * q + v] = poly_monomial(ai * u - aj * v)

    # Verify Hermiticity A[x][y] == conj(A[y][x])
    for x in range(n):
        for y in range(n):
            assert A[x][y] == poly_conj(A[y][x]), f"Non-Hermitian at r={r}, ({x},{y})"

    # Verify A^2 == q^2 I_n in Z[zeta_q]
    for x in range(n):
        for y in range(n):
            acc = poly_zero()
            for t in range(n):
                if A[x][t] != [0] * q and A[t][y] != [0] * q:
                    acc = poly_add(acc, poly_mul(A[x][t], A[t][y]))
            if x == y:
                acc[0] -= q * q
            assert is_zero_at_zeta(acc), f"A^2 mismatch at r={r}, ({x},{y}): {acc}"
    return n


# ---------------------------------------------------------------------------
# Theorem 2: Real Symmetric Rank-1 Hadamard Construction
# ---------------------------------------------------------------------------

def build_rank1_hadamard(H):
    """Given an h x h real Hadamard matrix H, build an r-partite real symmetric
    (+-1)-matrix of order r*h (r = h + 1) with A^2 = h^2 I_{r*h}.
    """
    h = len(H)
    r = h + 1
    n = r * h
    cols = [[H[row][a] for row in range(h)] for a in range(h)]
    pi = {}
    for i in range(r):
        others = [j for j in range(r) if j != i]
        pi[i] = {j: idx for idx, j in enumerate(others)}

    A = zeros(n, n)
    for i in range(r):
        for j in range(r):
            if i == j:
                continue
            ui = cols[pi[i][j]]
            uj = cols[pi[j][i]]
            r0, c0 = i * h, j * h
            for u in range(h):
                for v in range(h):
                    A[r0 + u][c0 + v] = ui[u] * uj[v]
    verify_real_symmetric_equality(A, r)
    return A


def build_explicit_A6():
    """Explicit 6x6 real symmetric tripartite matrix A_6 from Theorem 2 (r=3, H=H2)."""
    return build_rank1_hadamard(H2)


def verify_simple_graph_from_signed(A, r):
    """Verify M(G) = (1/2)(A + K_r kron J_m) is a symmetric (0,1) r-partite graph adjacency matrix."""
    n = len(A)
    m = n // r
    G = zeros(n, n)
    edges = 0
    for bi in range(r):
        for bj in range(r):
            r0, c0 = bi * m, bj * m
            for u in range(m):
                for v in range(m):
                    if bi == bj:
                        assert A[r0 + u][c0 + v] == 0
                        G[r0 + u][c0 + v] = 0
                    else:
                        val = A[r0 + u][c0 + v]
                        assert val in (-1, 1)
                        g = (val + 1) // 2
                        G[r0 + u][c0 + v] = g
                        if bi < bj:
                            edges += g
    assert is_symmetric(G)
    for i in range(n):
        assert G[i][i] == 0
    return G, edges


# ---------------------------------------------------------------------------
# Theorem 3: Monomial-Hadamard Lift (BH(q, 2^t) and C_q + i I_q at d = 2)
# ---------------------------------------------------------------------------

def build_monomial_lift_from_conference(Cq):
    """Given a q x q real symmetric conference matrix Cq, lift U = Cq + i I_q
    (a BH(q, 4) matrix) via 1 -> I2, i -> J2_SKEW to a 2q x 2q monomial-block
    orthogonal matrix M (M^T M = q I_{2q}), then form B_{ij} = M_{pi_i(j)} H2 M_{pi_j(i)}^T
    for r = q + 1 (order 2*r*q = 2*r*(r-1)).
    """
    q = len(Cq)
    r = q + 1
    M = matadd(kron(Cq, I2), kron(eye(q, 1), J2_SKEW))
    assert matmul(transpose(M), M) == eye(2 * q, q)
    # Extract q blocks of size 2q x 2
    m = 2 * q
    blocks = []
    for a in range(q):
        blk = [[M[row][2 * a + col] for col in range(2)] for row in range(m)]
        blocks.append(blk)

    pi = {}
    for i in range(r):
        others = [j for j in range(r) if j != i]
        pi[i] = {j: idx for idx, j in enumerate(others)}

    n = r * m
    A = zeros(n, n)
    for i in range(r):
        for j in range(r):
            if i == j:
                continue
            Mi = blocks[pi[i][j]]
            Mj = blocks[pi[j][i]]
            Bij = matmul(matmul(Mi, H2), transpose(Mj))
            r0, c0 = i * m, j * m
            for u in range(m):
                for v in range(m):
                    A[r0 + u][c0 + v] = Bij[u][v]
    verify_real_symmetric_equality(A, r)
    return A


def verify_negacyclic_representation(t):
    """Verify exact properties of d x d negacyclic shift P_d (d = 2^{t-1}) for BH(q, 2^t)."""
    d = 1 << (t - 1)
    P = zeros(d, d)
    for i in range(d - 1):
        P[i][i + 1] = 1
    P[d - 1][0] = -1
    # Check P^T P = I_d
    assert matmul(transpose(P), P) == eye(d, 1)
    # Check P^d = -I_d
    cur = eye(d, 1)
    for _ in range(d):
        cur = matmul(cur, P)
    assert cur == eye(d, -1)
    # Check P^{2d} = I_d
    assert matmul(cur, cur) == eye(d, 1)
    return d


# ---------------------------------------------------------------------------
# Theorem 4: Golden Doubling (A_2, H_8) & Pauli Disjoint-Support Golden Theorem
# ---------------------------------------------------------------------------

H4_EXACT = sylvester_hadamard(2)

A2_EXACT = [
    [0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 0, 0, 1, -1, 1, -1],
    [0, 0, 0, 0, 1, 1, -1, -1],
    [0, 0, 0, 0, 1, -1, -1, 1],
    [1, 1, 1, 1, 0, 0, 0, 0],
    [1, -1, 1, -1, 0, 0, 0, 0],
    [1, 1, -1, -1, 0, 0, 0, 0],
    [1, -1, -1, 1, 0, 0, 0, 0],
]

H8_EXACT = [
    [-1, -1, -1, 1, -1, -1, 1, -1],
    [-1, -1, -1, 1, 1, 1, -1, 1],
    [-1, -1, 1, -1, 1, -1, -1, -1],
    [1, 1, -1, 1, 1, -1, -1, -1],
    [-1, 1, 1, 1, -1, -1, -1, 1],
    [-1, 1, -1, -1, -1, 1, -1, -1],
    [1, -1, -1, -1, -1, -1, -1, 1],
    [-1, 1, -1, -1, 1, -1, 1, 1],
]


def verify_commuting_gadget_8x8():
    assert is_symmetric(A2_EXACT)
    assert is_r_partite_pm1(A2_EXACT, 2)
    assert matmul(A2_EXACT, A2_EXACT) == eye(8, 4)
    assert is_symmetric(H8_EXACT)
    for row in H8_EXACT:
        for val in row:
            assert val in (-1, 1)
    assert matmul(H8_EXACT, H8_EXACT) == eye(8, 8)
    assert matmul(H8_EXACT, A2_EXACT) == matmul(A2_EXACT, H8_EXACT)
    return True


def golden_double(A1, D1, r1):
    """Given an anticommuting-diagonal (Golden) r1-partite pair (A1, D1) of order r1*m1,
    return the permuted 2*r1-partite real symmetric (+-1)-matrix of order 8*r1*m1.
    """
    n1 = len(A1)
    assert n1 % r1 == 0
    m1 = n1 // r1
    assert is_symmetric(A1) and is_symmetric(D1)
    assert matmul(A1, D1) == matneg(matmul(D1, A1))
    assert matmul(A1, A1) == eye(n1, (r1 - 1) * m1)
    assert matmul(D1, D1) == eye(n1, m1)

    raw = matadd(kron(A1, H8_EXACT), kron(D1, A2_EXACT))
    # Permute tensor index ((p1, u1), (p2, u2)) -> ((p1, p2), (u1, u2))
    perm = []
    for p1 in range(r1):
        for p2 in range(2):
            for u1 in range(m1):
                for u2 in range(4):
                    perm.append(((p1 * m1 + u1) * 2 + p2) * 4 + u2)
    n_new = 8 * n1
    P = [[raw[perm[i]][perm[j]] for j in range(n_new)] for i in range(n_new)]
    verify_real_symmetric_equality(P, 2 * r1)
    return P


def build_golden_from_conference(Cs):
    """Every real symmetric conference matrix C_s gives a Golden pair (C_s kron H2, I_s kron B2)."""
    s = len(Cs)
    A1 = kron(Cs, H2)
    D1 = kron(eye(s, 1), B2)
    return A1, D1, s


def build_pauli_words(t):
    """Build the 2^t symmetric Pauli words Q_a in {Z, X}^{tensor t}."""
    h = 1 << t
    Qs = []
    for a in range(h):
        M = [[1]]
        for bit in range(t - 1, -1, -1):
            M = kron(M, X2 if ((a >> bit) & 1) else Z2)
        Qs.append(M)
    return Qs


def verify_pauli_disjoint_support(t):
    """Verify for h = 2^t:
    (i) every Q_a is symmetric {0, +-1} with Q_a^2 = I_h;
    (ii) the supports of Q_0, ..., Q_{h-1} partition [h] x [h] disjointly;
    (iii) H_h Q_a = Q_{h-1-a} H_h for every a in [h].
    """
    h = 1 << t
    Hh = sylvester_hadamard(t)
    Qs = build_pauli_words(t)
    cover = zeros(h, h)
    for a in range(h):
        Qa = Qs[a]
        assert is_symmetric(Qa)
        assert matmul(Qa, Qa) == eye(h, 1)
        assert matmul(Hh, Qa) == matmul(Qs[h - 1 - a], Hh)
        for i in range(h):
            for j in range(h):
                val = Qa[i][j]
                assert val in (-1, 0, 1)
                if val != 0:
                    cover[i][j] += 1
    for i in range(h):
        for j in range(h):
            assert cover[i][j] == 1, f"Support cover failed at t={t}, ({i},{j})"
    return h


def build_golden_pauli_power2(t):
    """Build exact Golden pair (A, D) for r = 2^t + 1 of order r * 4^t."""
    h = 1 << t
    r = h + 1
    Hh = sylvester_hadamard(t)
    Qs = build_pauli_words(t)
    cols = [[[Hh[row][a]] for row in range(h)] for a in range(h)]
    # Outer products u_a u_a^T
    outers = [matmul(cols[a], transpose(cols[a])) for a in range(h)]

    lbl = {}
    sgn = {}
    for d in range(1, h // 2 + 1):
        c = d - 1
        cbar = h - 1 - c
        for i in range(r):
            j = (i + d) % r
            lbl[(i, j)] = c
            sgn[(i, j)] = 1
            lbl[(j, i)] = cbar
            sgn[(j, i)] = -1

    m_part = h * h
    n = r * m_part
    A = zeros(n, n)
    D = zeros(n, n)
    for i in range(r):
        Ki = zeros(m_part, m_part)
        for j in range(r):
            if i == j:
                continue
            a = lbl[(i, j)]
            s = sgn[(i, j)]
            term = kron(outers[a], Qs[a] if s == 1 else matneg(Qs[a]))
            Ki = matadd(Ki, term)
        r0 = i * m_part
        for u in range(m_part):
            for v in range(m_part):
                val = Ki[u][v]
                assert val in (-1, 1)
                D[r0 + u][r0 + v] = val
        for j in range(r):
            if i == j:
                continue
            ai = lbl[(i, j)]
            aj = lbl[(j, i)]
            Bij = kron(matmul(cols[ai], transpose(cols[aj])), Hh)
            c0 = j * m_part
            for u in range(m_part):
                for v in range(m_part):
                    A[r0 + u][c0 + v] = Bij[u][v]

    verify_real_symmetric_equality(A, r)
    assert is_symmetric(D)
    assert matmul(D, D) == eye(n, m_part)
    assert matmul(A, D) == matneg(matmul(D, A))
    return A, D, r


def verify_belevitch_obstruction_2tp1_plus_2():
    """Verify 3 || (2^{t+1} + 1) for t == 0, 4 (mod 6), t >= 4 (so r-1 is NOT a sum of two squares)."""
    witnesses = []
    for t in [4, 6, 10, 12, 16, 18]:
        val = (1 << (t + 1)) + 1
        assert val % 3 == 0 and val % 9 != 0
        witnesses.append((t, val + 1, val))
    return witnesses


# ---------------------------------------------------------------------------
# Theorem 6: Exact Finite-Order Obstructions (r=3 m=1; r=4 m=1,2,3 in S_4 vs R_4)
# ---------------------------------------------------------------------------

def verify_r4_m2_symmetric_impossibility_exhaustive():
    """Exhaustively prove over Z that NO 8x8 real symmetric 4-partite (+-1) matrix
    satisfies A^2 = 6 I_8.
    By negating rows/cols in parts 2, 3, 4 we may normalize row 0 of B12, B13, B14 to [1, 1].
    """
    rows2 = [[a, b] for a in (-1, 1) for b in (-1, 1)]
    all2 = [[[a, b], [c, d]] for a in (-1, 1) for b in (-1, 1) for c in (-1, 1) for d in (-1, 1)]
    Z2 = [[0, 0], [0, 0]]
    I2_6 = eye(2, 6)

    # Also verify our 6-line algebraic lemma for all 2x2 (+-1) matrices:
    had2_list = []
    rank1_list = []
    for M in all2:
        rho = M[0][0] * M[1][0] + M[0][1] * M[1][1]
        gam = M[0][0] * M[0][1] + M[1][0] * M[1][1]
        assert rho in (-2, 0, 2) and gam in (-2, 0, 2)
        assert (rho == 0) == (gam == 0)
        if rho == 0:
            had2_list.append(M)
            # Check M u in {+-2 e_1, +-2 e_2} for every u in {+-1}^2
            for u in rows2:
                v0 = M[0][0] * u[0] + M[0][1] * u[1]
                v1 = M[1][0] * u[0] + M[1][1] * u[1]
                assert (abs(v0) == 2 and v1 == 0) or (v0 == 0 and abs(v1) == 2)
        else:
            rank1_list.append(M)
    assert len(had2_list) == 8 and len(rank1_list) == 8

    # Check Case 1 algebraic obstruction: no triple of 2x2 Hadamard matrices satisfies
    # B13 B34 B14^T == +- 2*sqrt(2) * J2_SKEW (in fact square of every entry of B13 B34 B14^T is in {0, 4, 16}, never 8!)
    for A in had2_list:
        for B in had2_list:
            for C in had2_list:
                P = matmul(matmul(A, B), transpose(C))
                # Check P != -P^T (equivalently P[0][0]==0 and P[1][1]==0 and P[0][1]==-P[1][0])
                # Note: (P)^2 = -8 I_2 is impossible over Z since det(P) = +-8, trace=0 => P[0][1]^2 = 8 impossible in Z!
                is_skew = (P[0][0] == 0 and P[1][1] == 0 and P[0][1] == -P[1][0])
                assert not is_skew

    # Full exhaustive verification over all normalized 8x8 real symmetric 4-partite matrices:
    solutions = 0
    for r12 in rows2:
        B12 = [[1, 1], r12]
        for r13 in rows2:
            B13 = [[1, 1], r13]
            for r14 in rows2:
                B14 = [[1, 1], r14]
                d1 = matadd(matadd(matmul(B12, transpose(B12)), matmul(B13, transpose(B13))),
                            matmul(B14, transpose(B14)))
                if d1 != I2_6:
                    continue
                for B23 in all2:
                    t1 = matmul(B13, transpose(B23))
                    for B24 in all2:
                        if matadd(t1, matmul(B14, transpose(B24))) != Z2:
                            continue
                        d2 = matadd(matadd(matmul(transpose(B12), B12), matmul(B23, transpose(B23))),
                                    matmul(B24, transpose(B24)))
                        if d2 != I2_6:
                            continue
                        t2 = matmul(B12, B23)
                        t3 = matmul(B12, B24)
                        for B34 in all2:
                            if matadd(t2, matmul(B14, transpose(B34))) != Z2:
                                continue
                            if matadd(t3, matmul(B13, B34)) != Z2:
                                continue
                            d3 = matadd(matadd(matmul(transpose(B13), B13), matmul(transpose(B23), B23)),
                                        matmul(B34, transpose(B34)))
                            d4 = matadd(matadd(matmul(transpose(B14), B14), matmul(transpose(B24), B24)),
                                        matmul(transpose(B34), B34))
                            if d3 != I2_6 or d4 != I2_6:
                                continue
                            if (matadd(matmul(transpose(B12), B13), matmul(B24, transpose(B34))) == Z2 and
                                matadd(matmul(transpose(B12), B14), matmul(B23, B34)) == Z2 and
                                matadd(matmul(transpose(B13), B14), matmul(transpose(B23), B24)) == Z2):
                                solutions += 1
    assert solutions == 0, f"Unexpected 8x8 symmetric 4-partite solution found: {solutions}"
    return True


def skew_conference_double(Cn):
    """Given a skew-symmetric conference matrix C_n of order n, return C_{2n} of order 2n."""
    n = len(Cn)
    In = eye(n, 1)
    top_right = matadd(In, Cn)
    bot_left = matadd(matneg(In), Cn)
    bot_right = matneg(Cn)
    out = zeros(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = Cn[i][j]
            out[i][n + j] = top_right[i][j]
            out[n + i][j] = bot_left[i][j]
            out[n + i][n + j] = bot_right[i][j]
    assert transpose(out) == matneg(out)
    assert is_r_partite_pm1(out, 2 * n)
    assert matmul(transpose(out), out) == eye(2 * n, 2 * n - 1)
    return out


def verify_nonsymmetric_r4_m1_m2():
    """Contrast: over R (non-symmetric), r=4 attains equality at m=1 (order 4) and m=2 (order 8);
    also verify Table 1 skew conference orders C_4, C_8, C_12, C_16, C_20."""
    C4 = paley_skew_conference(3)
    assert is_r_partite_pm1(C4, 4)
    assert matmul(transpose(C4), C4) == eye(4, 3)
    A8_ns = kron(C4, H2)
    assert is_r_partite_pm1(A8_ns, 4)
    assert matmul(transpose(A8_ns), A8_ns) == eye(8, 6)
    C8 = skew_conference_double(C4)
    C16 = skew_conference_double(C8)
    C12 = paley_skew_conference(11)
    C20 = paley_skew_conference(19)
    assert len(C8) == 8 and len(C12) == 12 and len(C16) == 16 and len(C20) == 20
    return True


# ---------------------------------------------------------------------------
# Self-AST audit (zero float literals, zero float() calls, zero float imports)
# ---------------------------------------------------------------------------

def audit_self_ast(script_path=None):
    if script_path is None:
        script_path = Path(__file__)
    else:
        script_path = Path(script_path)
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                float_imports += 1
    assert (float_literals, float_calls, float_imports) == (0, 0, 0), (
        f"AST audit failed: {(float_literals, float_calls, float_imports)}"
    )
    return (float_literals, float_calls, float_imports)


def run_all():
    ast_counts = audit_self_ast()
    print(f"[AST] verify_zero_float.py AST counts = {ast_counts}")

    # Theorem 1: exact cyclotomic verification for r = 2..10
    for r in range(2, 11):
        n = verify_theorem1_cyclotomic(r)
    print("[THM1] Exact cyclotomic Z[zeta_{r-1}] verification passed for all r = 2..10 (orders 2..90).")

    # Theorem 2: Rank-1 Real Hadamard for r = 3, 5, 9, 13
    A6 = build_explicit_A6()
    G6, e6 = verify_simple_graph_from_signed(A6, 3)
    A12_tri = kron(A6, H2)
    verify_real_symmetric_equality(A12_tri, 3)
    G12, e12 = verify_simple_graph_from_signed(A12_tri, 3)
    A20 = build_rank1_hadamard(sylvester_hadamard(2))
    A72 = build_rank1_hadamard(sylvester_hadamard(3))
    A156 = build_rank1_hadamard(paley_hadamard_3mod4(11))
    print(f"[THM2] Real symmetric Rank-1 Hadamard verified: r=3 (n=6, G6 edges={e6}, G12 edges={e12}), r=5 (n=20), r=9 (n=72), r=13 (n=156).")

    # Theorem 3: Monomial-Hadamard Lift (BH(q, 4) = C_q + i I_q at d = 2)
    for t in [2, 3, 4]:
        verify_negacyclic_representation(t)
    C6 = paley_symmetric_conference(5)
    A84 = build_monomial_lift_from_conference(C6)
    C10 = paley_symmetric_conference(9) if False else None
    # Note: 9 is a prime power 3^2 == 1 (mod 4), build Paley C_10 over GF(9) and C_14 over GF(13)!
    C14 = paley_symmetric_conference(13)
    # Verify M^T M = 14 I_28 for q=14 (r=15, order 420) and full A_84 (r=7, order 84) + C_18 over GF(17) (r=19)
    M28 = matadd(kron(C14, I2), kron(eye(14, 1), J2_SKEW))
    assert matmul(transpose(M28), M28) == eye(28, 14)
    C18 = paley_symmetric_conference(17)
    M36 = matadd(kron(C18, I2), kron(eye(18, 1), J2_SKEW))
    assert matmul(transpose(M36), M36) == eye(36, 18)
    # Also build exact GF(9) Paley conference matrix C_10 -> full A_220 (r=11, order 220)!
    # GF(9) = F_3[i]/(i^2 + 1): elements (a, b) for a, b in {0, 1, 2}. Squares are {(1,0),(2,0),(0,1),(0,2)}!
    gf9 = [(a, b) for a in range(3) for b in range(3)]
    sq9 = set()
    for a, b in gf9:
        if (a, b) != (0, 0):
            # (a + bi)^2 = (a^2 - b^2) + (2ab)i mod 3
            sq9.add(((a * a - b * b) % 3, (2 * a * b) % 3))
    assert len(sq9) == 4
    C10 = zeros(10, 10)
    for i in range(1, 10):
        C10[0][i] = C10[i][0] = 1
    for i, (a1, b1) in enumerate(gf9):
        for j, (a2, b2) in enumerate(gf9):
            if i != j:
                diff = ((a1 - a2) % 3, (b1 - b2) % 3)
                C10[i + 1][j + 1] = 1 if diff in sq9 else -1
    assert is_symmetric(C10) and matmul(C10, C10) == eye(10, 9)
    A220 = build_monomial_lift_from_conference(C10)
    print("[THM3] Monomial-Hadamard Lift verified: negacyclic d=2,4,8; full A_84 (r=7), full A_220 (r=11), M^T M = q I_{2q} for q=14,18 (r=15,19).")

    # Theorem 4: Golden Doubling (A_2, H_8) & Pauli Disjoint-Support Golden Theorem
    verify_commuting_gadget_8x8()
    # r = 2 -> r = 4 (P_32)
    C2 = [[0, 1], [1, 0]]
    A1_2, D1_2, _ = build_golden_from_conference(C2)
    P32 = golden_double(A1_2, D1_2, 2)
    # r = 6 -> r = 12 (P_96)
    A1_6, D1_6, _ = build_golden_from_conference(C6)
    P96 = golden_double(A1_6, D1_6, 6)
    # r = 10 -> r = 20 (P_160)
    A1_10, D1_10, _ = build_golden_from_conference(C10)
    P160 = golden_double(A1_10, D1_10, 10)
    # Pauli Disjoint-Support Golden Theorem for t = 1, 2, 3, 4 (disjoint support & H Q = Q_bar H)
    for t in [1, 2, 3, 4]:
        verify_pauli_disjoint_support(t)
    # Full Golden pairs (A, D) for t=1 (r=3, order 12 -> 2r=6, order 96) and t=2 (r=5, order 80)
    A_g3, D_g3, _ = build_golden_pauli_power2(1)
    P96_r6 = golden_double(A_g3, D_g3, 3)
    A_g5, D_g5, _ = build_golden_pauli_power2(2)
    bel_w = verify_belevitch_obstruction_2tp1_plus_2()
    print(f"[THM4] Golden Doubling verified: P_32 (r=4), P_96 (r=12), P_160 (r=20); Pauli Golden t=1..4 (full r=3 n=12 -> r=6 n=96, r=5 n=80); Belevitch non-conference r={[w[1] for w in bel_w]}.")

    # Theorem 6: Finite-Order Obstructions
    verify_r4_m2_symmetric_impossibility_exhaustive()
    verify_nonsymmetric_r4_m1_m2()
    print("[THM6] Finite-order obstructions verified: exhaustive S_4(8) impossibility (0 solutions) + R_4(4), R_4(8) contrast.")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    run_all()
