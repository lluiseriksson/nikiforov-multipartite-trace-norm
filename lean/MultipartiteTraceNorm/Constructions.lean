/-
  MultipartiteTraceNorm/Constructions.lean
  Kernel-checked exact finite constructions and obstructions.
  Author: Lluis Eriksson
-/
import MultipartiteTraceNorm.Basic

namespace MultipartiteTraceNorm

def A6 : IMat 6 6 := fun i j =>
  match i.1, j.1 with
  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => 1  | 0, 5 => 1
  | 1, 2 => 1  | 1, 3 => 1  | 1, 4 => -1 | 1, 5 => -1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 4 => 1  | 2, 5 => -1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 4 => -1 | 3, 5 => 1
  | 4, 0 => 1  | 4, 1 => -1 | 4, 2 => 1  | 4, 3 => -1
  | 5, 0 => 1  | 5, 1 => -1 | 5, 2 => -1 | 5, 3 => 1
  | _, _ => 0

theorem A6_sym : mSym A6 := by intro i j; revert i j; decide

theorem A6_tripartite_pm1 :
    ∀ i j : Fin 6,
      (i.1 / 2 = j.1 / 2 → A6 i j = 0) ∧
      (i.1 / 2 ≠ j.1 / 2 → A6 i j = 1 ∨ A6 i j = -1) := by decide

theorem A6_square : ∀ i j : Fin 6, mmul A6 A6 i j = mscaleI 6 4 i j := by decide

def A1_4 : IMat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 2 => 1 | 0, 3 => 1
  | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => 1
  | 3, 0 => 1 | 3, 1 => -1
  | _, _ => 0

def D1_4 : IMat 4 4 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1  | 0, 1 => -1
  | 1, 0 => -1 | 1, 1 => -1
  | 2, 2 => 1  | 2, 3 => -1
  | 3, 2 => -1 | 3, 3 => -1
  | _, _ => 0

def A2_8 : IMat 8 8 := fun i j =>
  match i.1, j.1 with
  | 0, 4 => 1 | 0, 5 => 1  | 0, 6 => 1  | 0, 7 => 1
  | 1, 4 => 1 | 1, 5 => -1 | 1, 6 => 1  | 1, 7 => -1
  | 2, 4 => 1 | 2, 5 => 1  | 2, 6 => -1 | 2, 7 => -1
  | 3, 4 => 1 | 3, 5 => -1 | 3, 6 => -1 | 3, 7 => 1
  | 4, 0 => 1 | 4, 1 => 1  | 4, 2 => 1  | 4, 3 => 1
  | 5, 0 => 1 | 5, 1 => -1 | 5, 2 => 1  | 5, 3 => -1
  | 6, 0 => 1 | 6, 1 => 1  | 6, 2 => -1 | 6, 3 => -1
  | 7, 0 => 1 | 7, 1 => -1 | 7, 2 => -1 | 7, 3 => 1
  | _, _ => 0

def H8 : IMat 8 8 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => -1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 1  | 0, 4 => -1 | 0, 5 => -1 | 0, 6 => 1  | 0, 7 => -1
  | 1, 0 => -1 | 1, 1 => -1 | 1, 2 => -1 | 1, 3 => 1  | 1, 4 => 1  | 1, 5 => 1  | 1, 6 => -1 | 1, 7 => 1
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1 | 2, 4 => 1  | 2, 5 => -1 | 2, 6 => -1 | 2, 7 => -1
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => 1  | 3, 4 => 1  | 3, 5 => -1 | 3, 6 => -1 | 3, 7 => -1
  | 4, 0 => -1 | 4, 1 => 1  | 4, 2 => 1  | 4, 3 => 1  | 4, 4 => -1 | 4, 5 => -1 | 4, 6 => -1 | 4, 7 => 1
  | 5, 0 => -1 | 5, 1 => 1  | 5, 2 => -1 | 5, 3 => -1 | 5, 4 => -1 | 5, 5 => 1  | 5, 6 => -1 | 5, 7 => -1
  | 6, 0 => 1  | 6, 1 => -1 | 6, 2 => -1 | 6, 3 => -1 | 6, 4 => -1 | 6, 5 => -1 | 6, 6 => -1 | 6, 7 => 1
  | 7, 0 => -1 | 7, 1 => 1  | 7, 2 => -1 | 7, 3 => -1 | 7, 4 => 1  | 7, 5 => -1 | 7, 6 => 1  | 7, 7 => 1
  | _, _ => 0

theorem A1_4_sym : mSym A1_4 := by intro i j; revert i j; decide
theorem D1_4_sym : mSym D1_4 := by intro i j; revert i j; decide
theorem A2_8_sym : mSym A2_8 := by intro i j; revert i j; decide
theorem H8_sym : mSym H8 := by intro i j; revert i j; decide

theorem A1_4_sq : mmul A1_4 A1_4 = mscaleI 4 2 := by funext i j; revert i j; decide
theorem D1_4_sq : mmul D1_4 D1_4 = mscaleI 4 2 := by funext i j; revert i j; decide
theorem A2_8_sq : mmul A2_8 A2_8 = mscaleI 8 4 := by funext i j; revert i j; decide
theorem H8_sq : mmul H8 H8 = mscaleI 8 8 := by funext i j; revert i j; decide

theorem A1_D1_anti : ∀ i j : Fin 4, mmul A1_4 D1_4 i j + mmul D1_4 A1_4 i j = 0 := by decide
theorem H8_A2_comm : mmul H8 A2_8 = mmul A2_8 H8 := by funext i j; revert i j; decide

def P32 : KMat 4 8 := kadd (kprod A1_4 H8) (kprod D1_4 A2_8)

theorem P32_square :
    kmul P32 P32 = fun p q => if p = q then 24 else 0 := by
  have h := golden_doubling_square A1_4 D1_4 A2_8 H8 2 2 4 8
    A1_4_sq D1_4_sq A2_8_sq H8_sq A1_D1_anti H8_A2_comm
  simpa [P32] using h

theorem P32_sym : ∀ p q, P32 p q = P32 q p :=
  golden_doubling_sym A1_4 D1_4 A2_8 H8 A1_4_sym D1_4_sym A2_8_sym H8_sym

theorem P32_four_partite_pm1 :
    ∀ p q : Fin 4 × Fin 8,
      ((p.1.1 / 2 = q.1.1 / 2 ∧ p.2.1 / 4 = q.2.1 / 4) → P32 p q = 0) ∧
      (¬(p.1.1 / 2 = q.1.1 / 2 ∧ p.2.1 / 4 = q.2.1 / 4) → P32 p q = 1 ∨ P32 p q = -1) := by
  rintro ⟨i1, i2⟩ ⟨j1, j2⟩
  revert i1 i2 j1 j2
  decide

def H2m : IMat 2 2 := fun i j => if i.1 = 1 ∧ j.1 = 1 then -1 else 1
def Z2m : IMat 2 2 := fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 1 ∧ j.1 = 1 then -1 else 0
def X2m : IMat 2 2 := fun i j => if i.1 ≠ j.1 then 1 else 0

theorem pauli_2x2_conj_Z : mmul H2m Z2m = mmul X2m H2m := by funext i j; revert i j; decide
theorem pauli_2x2_conj_X : mmul H2m X2m = mmul Z2m H2m := by funext i j; revert i j; decide
theorem pauli_2x2_disjoint : ∀ i j : Fin 2, (Z2m i j = 0 ∧ (X2m i j = 1 ∨ X2m i j = -1)) ∨
    (X2m i j = 0 ∧ (Z2m i j = 1 ∨ Z2m i j = -1)) := by decide

def J2m : IMat 2 2 := fun i j =>
  match i.1, j.1 with
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

theorem J2m_skew_orth :
    mmul (mtrans J2m) J2m = mscaleI 2 1 ∧ mmul J2m J2m = mscaleI 2 (-1) := by
  constructor <;> (funext i j; revert i j; decide)

def bSign (b : Bool) : Int := if b then 1 else -1

def mat2 (a b c d : Bool) : IMat 2 2 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => bSign a
  | 0, 1 => bSign b
  | 1, 0 => bSign c
  | _, _ => bSign d

def rowInner2 (a b c d : Bool) : Int := bSign a * bSign c + bSign b * bSign d
def colInner2 (a b c d : Bool) : Int := bSign a * bSign b + bSign c * bSign d

theorem mat2_hadamard_or_rank1 :
    ∀ a b c d : Bool,
      (rowInner2 a b c d = 0 ∨ rowInner2 a b c d = 2 ∨ rowInner2 a b c d = -2) ∧
      (rowInner2 a b c d = 0 ↔ colInner2 a b c d = 0) := by decide

theorem mat2_hadamard_times_sign_vec :
    ∀ a b c d u0 u1 : Bool,
      rowInner2 a b c d = 0 →
      let v0 := bSign a * bSign u0 + bSign b * bSign u1
      let v1 := bSign c * bSign u0 + bSign d * bSign u1
      (v0 = 0 ∧ (v1 = 2 ∨ v1 = -2)) ∨ ((v0 = 2 ∨ v0 = -2) ∧ v1 = 0) := by decide

theorem mat2_hadamard_triple_not_skew :
    ∀ a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : Bool,
      rowInner2 a1 b1 c1 d1 = 0 →
      rowInner2 a2 b2 c2 d2 = 0 →
      rowInner2 a3 b3 c3 d3 = 0 →
      let P := mmul (mmul (mat2 a1 b1 c1 d1) (mat2 a2 b2 c2 d2)) (mtrans (mat2 a3 b3 c3 d3))
      ¬(P 0 0 = 0 ∧ P 1 1 = 0 ∧ P 0 1 + P 1 0 = 0) := by decide

theorem mat2_hadamard_prod_nonzero :
    ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Bool,
      rowInner2 a1 b1 c1 d1 = 0 →
      rowInner2 a2 b2 c2 d2 = 0 →
      let P := mmul (mat2 a1 b1 c1 d1) (mtrans (mat2 a2 b2 c2 d2))
      ¬(P 0 0 = 0 ∧ P 0 1 = 0 ∧ P 1 0 = 0 ∧ P 1 1 = 0) := by decide

end MultipartiteTraceNorm

