/-
  MultipartiteTraceNorm/Basic.lean
  Parametric Init-only formalization of core algebraic and number-theoretic theorems for:
  "Maximal Trace and Schatten Norms of Tripartite and r-Partite Matrices and Graphs"
  Author: Lluis Eriksson
-/

namespace MultipartiteTraceNorm

/-- Sum of an integer-valued function over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_const (n : Nat) (c : Int) : finSum (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => simp only [finSum, ih, Int.add_mul]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_dvd {n : Nat} (d : Int) (f : Fin n → Int) (h : ∀ i, d ∣ f i) :
    d ∣ finSum f := by
  induction n with
  | zero => exact ⟨0, by simp [finSum]⟩
  | succ n ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_ite_eq {n : Nat} (i₀ : Fin n) (f : Fin n → Int) :
    finSum (fun i => if i = i₀ then f i else 0) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    cases i₀ using Fin.lastCases with
    | last =>
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
      simp [h0]
    | cast j =>
      have hne : Fin.last n ≠ j.castSucc := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
      have hrec : finSum (fun i : Fin n => if i.castSucc = j.castSucc then f i.castSucc else 0) =
                  f j.castSucc := by
        rw [finSum_congr (g := fun i : Fin n => if i = j then f i.castSucc else 0)]
        · exact ih j (fun i => f i.castSucc)
        · intro i
          simp [Fin.castSucc_inj]
      simp [hne, hrec]

-- Section 1: General Real Parity Obstructions (Theorem 6)

def isSign (x : Int) : Prop := x = 1 ∨ x = -1

theorem parity_two_rows_even {N : Nat} (u v : Fin N → Int)
    (hu : ∀ k, isSign (u k)) (hv : ∀ k, isSign (v k))
    (horth : finSum (fun k => u k * v k) = 0) :
    (2 : Int) ∣ (N : Int) := by
  have hterm : ∀ k, (2 : Int) ∣ (1 + u k * v k) := by
    intro k
    rcases hu k with h1 | h1 <;> rcases hv k with h2 | h2 <;> simp [h1, h2]
  have hdvd := finSum_dvd 2 (fun k => 1 + u k * v k) hterm
  rw [finSum_add, finSum_const, horth] at hdvd
  simpa using hdvd

theorem parity_three_rows_mod4 {N : Nat} (u v w : Fin N → Int)
    (hu : ∀ k, isSign (u k)) (hv : ∀ k, isSign (v k)) (hw : ∀ k, isSign (w k))
    (huv : finSum (fun k => u k * v k) = 0)
    (huw : finSum (fun k => u k * w k) = 0)
    (hvw : finSum (fun k => v k * w k) = 0) :
    (4 : Int) ∣ (N : Int) := by
  have hid : ∀ k, (1 + u k * v k) * (1 + u k * w k) =
      1 + u k * v k + u k * w k + v k * w k := by
    intro k
    rcases hu k with h1 | h1 <;> rcases hv k with h2 | h2 <;> rcases hw k with h3 | h3 <;>
      simp [h1, h2, h3]
  have hterm : ∀ k, (4 : Int) ∣ ((1 + u k * v k) * (1 + u k * w k)) := by
    intro k
    rcases hu k with h1 | h1 <;> rcases hv k with h2 | h2 <;> rcases hw k with h3 | h3 <;>
      simp [h1, h2, h3]
  have hdvd := finSum_dvd 4 (fun k => (1 + u k * v k) * (1 + u k * w k)) hterm
  rw [finSum_congr hid] at hdvd
  rw [finSum_add, finSum_add, finSum_add, finSum_const, huv, huw, hvw] at hdvd
  simpa using hdvd

-- Section 2: Order-3 Tripartite Obstruction Over Complex Pairs (Theorem 6)

private theorem sq_re_im_id (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) + (b * c - a * d) * (b * c - a * d) =
    (a * a + b * b) * (c * c + d * d) := by
  have h1 : a * c * (a * c) = a * a * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
  have h2 : b * d * (b * d) = b * b * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
  have h3 : b * c * (b * c) = b * b * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
  have h4 : a * d * (a * d) = a * a * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
  have h5 : a * c * (b * d) = b * c * (a * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc, Int.mul_comm a b,
        Int.mul_assoc b a (c * d), Int.mul_left_comm a c d, ← Int.mul_assoc]
  have h6 : b * d * (a * c) = a * d * (b * c) := by
    rw [Int.mul_comm (b * d), h5, Int.mul_comm (b * c)]
  have hexp1 : (a * c + b * d) * (a * c + b * d) =
      a * c * (a * c) + a * c * (b * d) + (b * d * (a * c) + b * d * (b * d)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hexp2 : (b * c - a * d) * (b * c - a * d) =
      b * c * (b * c) - b * c * (a * d) - (a * d * (b * c) - a * d * (a * d)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hexp3 : (a * a + b * b) * (c * c + d * d) =
      a * a * (c * c) + a * a * (d * d) + (b * b * (c * c) + b * b * (d * d)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  rw [hexp1, hexp2, hexp3, h1, h2, h3, h4, h5, h6]
  omega

theorem tripartite_order3_impossible (b_re b_im d_re d_im : Int)
    (hb : b_re * b_re + b_im * b_im > 0)
    (hd : d_re * d_re + d_im * d_im > 0)
    (hre : b_re * d_re + b_im * d_im = 0)
    (him : b_im * d_re - b_re * d_im = 0) : False := by
  have hnorm := sq_re_im_id b_re b_im d_re d_im
  rw [hre, him] at hnorm
  have hpos : (b_re * b_re + b_im * b_im) * (d_re * d_re + d_im * d_im) > 0 :=
    Int.mul_pos hb hd
  omega

-- Section 3: Belevitch Mod-9 Obstruction for r = 2^(t+1) + 2 (Theorem 4.3)

theorem pow2_mod9_period (k : Nat) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (6 * (k + 1)) = 2 ^ (6 * k) * 64 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [h, Nat.mul_mod, ih]

theorem belevitch_mod9_case0 (k : Nat) : (2 ^ (6 * k + 1) + 1) % 9 = 3 := by
  rw [Nat.pow_succ, Nat.add_mod, Nat.mul_mod, pow2_mod9_period k]

theorem belevitch_mod9_case4 (k : Nat) : (2 ^ (6 * k + 4 + 1) + 1) % 9 = 6 := by
  have h : 2 ^ (6 * k + 4 + 1) = 2 ^ (6 * k) * 32 := by
    rw [show 6 * k + 4 + 1 = 6 * k + 5 by omega, Nat.pow_add]
  rw [h, Nat.add_mod, Nat.mul_mod, pow2_mod9_period k]

theorem belevitch_exact_div3_not9 (t : Nat) (ht : (∃ k, t = 6 * k) ∨ (∃ k, t = 6 * k + 4)) :
    (2 ^ (t + 1) + 1) % 3 = 0 ∧ (2 ^ (t + 1) + 1) % 9 ≠ 0 := by
  have hmod3 : ∀ n : Nat, n % 3 = (n % 9) % 3 := fun n => (Nat.mod_mod_of_dvd n ⟨3, rfl⟩).symm
  rcases ht with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h := belevitch_mod9_case0 k
    refine ⟨?_, ?_⟩
    · rw [hmod3, h]
    · intro h0; rw [h] at h0; exact absurd h0 (by decide)
  · have h := belevitch_mod9_case4 k
    refine ⟨?_, ?_⟩
    · rw [hmod3, h]
    · intro h0; rw [h] at h0; exact absurd h0 (by decide)

-- Section 4: Parametric Matrix Algebra & Golden Doubling Identity (Theorem 4.1)

abbrev IMat (m n : Nat) := Fin m → Fin n → Int

def mmul {m k n : Nat} (A : IMat m k) (B : IMat k n) : IMat m n :=
  fun i j => finSum (fun t => A i t * B t j)

def mtrans {m n : Nat} (A : IMat m n) : IMat n m :=
  fun i j => A j i

def mscaleI (n : Nat) (c : Int) : IMat n n :=
  fun i j => if i = j then c else 0

def mSym {n : Nat} (A : IMat n n) : Prop :=
  ∀ i j, A i j = A j i

abbrev KMat (n1 n2 : Nat) := (Fin n1 × Fin n2) → (Fin n1 × Fin n2) → Int

def kprod {n1 n2 : Nat} (A : IMat n1 n1) (B : IMat n2 n2) : KMat n1 n2 :=
  fun p q => A p.1 q.1 * B p.2 q.2

def kadd {n1 n2 : Nat} (X Y : KMat n1 n2) : KMat n1 n2 :=
  fun p q => X p q + Y p q

def kmul {n1 n2 : Nat} (X Y : KMat n1 n2) : KMat n1 n2 :=
  fun p q => finSum (fun i1 : Fin n1 => finSum (fun i2 : Fin n2 => X p (i1, i2) * Y (i1, i2) q))

theorem kprod_mul {n1 n2 : Nat} (A C : IMat n1 n1) (B D : IMat n2 n2) :
    kmul (kprod A B) (kprod C D) = kprod (mmul A C) (mmul B D) := by
  funext p q
  simp only [kmul, kprod, mmul]
  have h1 : ∀ i1 : Fin n1,
      finSum (fun i2 : Fin n2 => A p.1 i1 * B p.2 i2 * (C i1 q.1 * D i2 q.2)) =
      (A p.1 i1 * C i1 q.1) * finSum (fun i2 : Fin n2 => B p.2 i2 * D i2 q.2) := by
    intro i1
    rw [← finSum_mul_left]
    apply finSum_congr
    intro i2
    simp only [Int.mul_assoc]
    congr 1
    rw [Int.mul_left_comm]
  rw [finSum_congr h1, finSum_mul_right]

theorem kmul_kadd_left {n1 n2 : Nat} (X Y Z : KMat n1 n2) :
    kmul (kadd X Y) Z = kadd (kmul X Z) (kmul Y Z) := by
  funext p q
  simp only [kmul, kadd]
  have h1 : ∀ i1 : Fin n1,
      finSum (fun i2 : Fin n2 => (X p (i1, i2) + Y p (i1, i2)) * Z (i1, i2) q) =
      finSum (fun i2 : Fin n2 => X p (i1, i2) * Z (i1, i2) q) +
      finSum (fun i2 : Fin n2 => Y p (i1, i2) * Z (i1, i2) q) := by
    intro i1
    rw [← finSum_add]
    apply finSum_congr
    intro i2
    exact Int.add_mul _ _ _
  rw [finSum_congr h1, finSum_add]

theorem kmul_kadd_right {n1 n2 : Nat} (X Y Z : KMat n1 n2) :
    kmul X (kadd Y Z) = kadd (kmul X Y) (kmul X Z) := by
  funext p q
  simp only [kmul, kadd]
  have h1 : ∀ i1 : Fin n1,
      finSum (fun i2 : Fin n2 => X p (i1, i2) * (Y (i1, i2) q + Z (i1, i2) q)) =
      finSum (fun i2 : Fin n2 => X p (i1, i2) * Y (i1, i2) q) +
      finSum (fun i2 : Fin n2 => X p (i1, i2) * Z (i1, i2) q) := by
    intro i1
    rw [← finSum_add]
    apply finSum_congr
    intro i2
    exact Int.mul_add _ _ _
  rw [finSum_congr h1, finSum_add]

theorem golden_doubling_square {n1 n2 : Nat}
    (A1 D1 : IMat n1 n1) (A2 H2 : IMat n2 n2)
    (w1 d1 w2 h2 : Int)
    (hA1 : mmul A1 A1 = mscaleI n1 w1)
    (hD1 : mmul D1 D1 = mscaleI n1 d1)
    (hA2 : mmul A2 A2 = mscaleI n2 w2)
    (hH2 : mmul H2 H2 = mscaleI n2 h2)
    (hanti : ∀ i j, mmul A1 D1 i j + mmul D1 A1 i j = 0)
    (hcomm : mmul H2 A2 = mmul A2 H2) :
    kmul (kadd (kprod A1 H2) (kprod D1 A2)) (kadd (kprod A1 H2) (kprod D1 A2)) =
    fun p q => if p = q then w1 * h2 + d1 * w2 else 0 := by
  rw [kmul_kadd_left, kmul_kadd_right, kmul_kadd_right]
  rw [kprod_mul, kprod_mul, kprod_mul, kprod_mul]
  rw [hA1, hD1, hA2, hH2, hcomm]
  funext p q
  simp only [kadd, kprod, mscaleI]
  have hcross : mmul A1 D1 p.1 q.1 * mmul A2 H2 p.2 q.2 +
      mmul D1 A1 p.1 q.1 * mmul A2 H2 p.2 q.2 = 0 := by
    rw [← Int.add_mul, hanti p.1 q.1, Int.zero_mul]
  have hdiag : (if p.1 = q.1 then w1 else 0) * (if p.2 = q.2 then h2 else 0) +
      (if p.1 = q.1 then d1 else 0) * (if p.2 = q.2 then w2 else 0) =
      if p = q then w1 * h2 + d1 * w2 else 0 := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    by_cases h1 : p1 = q1 <;> by_cases h2' : p2 = q2 <;> simp [h1, h2']
  omega

theorem golden_doubling_sym {n1 n2 : Nat}
    (A1 D1 : IMat n1 n1) (A2 H2 : IMat n2 n2)
    (sA1 : mSym A1) (sD1 : mSym D1) (sA2 : mSym A2) (sH2 : mSym H2) :
    ∀ p q, kadd (kprod A1 H2) (kprod D1 A2) p q = kadd (kprod A1 H2) (kprod D1 A2) q p := by
  intro p q
  simp only [kadd, kprod, sA1 p.1 q.1, sD1 p.1 q.1, sA2 p.2 q.2, sH2 p.2 q.2]

end MultipartiteTraceNorm
