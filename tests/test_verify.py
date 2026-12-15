"""Pytest suite with positive theorems and adversarial negative controls.
Author: Lluis Eriksson
"""

import copy
import sys
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf


def test_ast_zero_float():
    assert vzf.audit_self_ast(ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)


def test_theorem1_cyclotomic_all_r():
    for r in range(2, 10):
        assert vzf.verify_theorem1_cyclotomic(r) == r * (r - 1)


def test_theorem2_real_hadamard_family():
    A6 = vzf.build_explicit_A6()
    assert vzf.verify_real_symmetric_equality(A6, 3)
    A20 = vzf.build_rank1_hadamard(vzf.sylvester_hadamard(2))
    assert vzf.verify_real_symmetric_equality(A20, 5)
    A72 = vzf.build_rank1_hadamard(vzf.sylvester_hadamard(3))
    assert vzf.verify_real_symmetric_equality(A72, 9)


def test_theorem3_monomial_lift_r7():
    C6 = vzf.paley_symmetric_conference(5)
    A84 = vzf.build_monomial_lift_from_conference(C6)
    assert len(A84) == 84
    assert vzf.verify_real_symmetric_equality(A84, 7)


def test_theorem4_golden_doubling_and_pauli():
    assert vzf.verify_commuting_gadget_8x8()
    C2 = [[0, 1], [1, 0]]
    A1, D1, r1 = vzf.build_golden_from_conference(C2)
    P32 = vzf.golden_double(A1, D1, r1)
    assert len(P32) == 32
    assert vzf.verify_real_symmetric_equality(P32, 4)

    C6 = vzf.paley_symmetric_conference(5)
    A1_6, D1_6, r1_6 = vzf.build_golden_from_conference(C6)
    P96 = vzf.golden_double(A1_6, D1_6, r1_6)
    assert len(P96) == 96
    assert vzf.verify_real_symmetric_equality(P96, 12)

    for t in [1, 2, 3, 4]:
        assert vzf.verify_pauli_disjoint_support(t) == (1 << t)
    A_g3, D_g3, r_g3 = vzf.build_golden_pauli_power2(1)
    assert r_g3 == 3 and len(A_g3) == 12
    witnesses = vzf.verify_belevitch_obstruction_2tp1_plus_2()
    assert (4, 34, 33) in witnesses and (6, 130, 129) in witnesses


def test_theorem6_obstructions():
    assert vzf.verify_r4_m2_symmetric_impossibility_exhaustive()
    assert vzf.verify_nonsymmetric_r4_m1_m2()


# ---------------------------------------------------------------------------
# Adversarial negative controls (must fail loudly!)
# ---------------------------------------------------------------------------

def test_negative_sign_flip_breaks_A6():
    A6 = copy.deepcopy(vzf.build_explicit_A6())
    A6[0][2] = -A6[0][2]
    A6[2][0] = -A6[2][0]
    with pytest.raises(AssertionError):
        vzf.verify_real_symmetric_equality(A6, 3)


def test_negative_nonzero_diagonal_block_breaks_partiteness():
    A6 = copy.deepcopy(vzf.build_explicit_A6())
    A6[0][1] = 1
    A6[1][0] = 1
    assert not vzf.is_r_partite_pm1(A6, 3)
    with pytest.raises(AssertionError):
        vzf.verify_real_symmetric_equality(A6, 3)


def test_negative_asymmetric_matrix_rejected():
    A6 = copy.deepcopy(vzf.build_explicit_A6())
    A6[0][2] = -A6[0][2]
    assert not vzf.is_symmetric(A6)
    with pytest.raises(AssertionError):
        vzf.verify_real_symmetric_equality(A6, 3)


def test_negative_non_anticommuting_D_rejected_by_golden_double():
    C2 = [[0, 1], [1, 0]]
    A1 = vzf.kron(C2, vzf.H2)
    # Using H2 instead of B2 makes D1 COMMUTE with A1 instead of anticommuting!
    D1_bad = vzf.kron(vzf.eye(2, 1), vzf.H2)
    with pytest.raises(AssertionError):
        vzf.golden_double(A1, D1_bad, 2)


def test_negative_nonsymmetric_C4_rejected_as_symmetric():
    C4 = vzf.paley_skew_conference(3)
    with pytest.raises(AssertionError):
        vzf.verify_real_symmetric_equality(C4, 4)


def test_negative_wrong_r_rejected():
    A6 = vzf.build_explicit_A6()
    with pytest.raises(AssertionError):
        vzf.verify_real_symmetric_equality(A6, 2)
