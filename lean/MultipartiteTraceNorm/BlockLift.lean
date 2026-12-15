/-
  MultipartiteTraceNorm/BlockLift.lean
  Parametric Init-only formal proof of the Monomial-Hadamard / Rank-1 Block Lift
  orthogonality and symmetry identities (Theorems 2 & 3) for arbitrary (r, q, m, d).
  Author: Lluis Eriksson
-/
import MultipartiteTraceNorm.Basic

namespace MultipartiteTraceNorm

theorem mmul_assoc {m k l n : Nat} (A : IMat m k) (B : IMat k l) (C : IMat l n) :
    mmul (mmul A B) C = mmul A (mmul B C) := by
  funext i j
  simp only [mmul]
  have h1 : ∀ t2 : Fin l,
      finSum (fun t1 : Fin k => A i t1 * B t1 t2) * C t2 j =
      finSum (fun t1 : Fin k => A i t1 * (B t1 t2 * C t2 j)) := by
    intro t2
    rw [← finSum_mul_right]
    apply finSum_congr
    intro t1
    exact Int.mul_assoc _ _ _
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro t1
  rw [finSum_mul_left]

theorem mmul_scaleI_left {m n : Nat} (c : Int) (A : IMat m n) :
    mmul (mscaleI m c) A = fun i j => c * A i j := by
  funext i j
  simp only [mmul, mscaleI]
  have h1 : ∀ t : Fin m, (if i = t then c else 0) * A t j = if t = i then c * A t j else 0 := by
    intro t
    by_cases ht : t = i
    · subst ht; simp
    · have ht' : i ≠ t := Ne.symm ht
      simp [ht, ht']
  rw [finSum_congr h1, finSum_ite_eq i]

theorem mmul_scaleI_right {m n : Nat} (A : IMat m n) (c : Int) :
    mmul A (mscaleI n c) = fun i j => A i j * c := by
  funext i j
  simp only [mmul, mscaleI]
  have h1 : ∀ t : Fin n, A i t * (if t = j then c else 0) = if t = j then A i t * c else 0 := by
    intro t
    by_cases ht : t = j
    · subst ht; simp
    · simp [ht]
  rw [finSum_congr h1, finSum_ite_eq j]

theorem mmul_zero_left {m k n : Nat} (B : IMat k n) :
    mmul (fun (_ : Fin m) (_ : Fin k) => (0 : Int)) B = fun _ _ => 0 := by
  funext i j
  simp [mmul, finSum_zero]

theorem mmul_zero_right {m k n : Nat} (A : IMat m k) :
    mmul A (fun (_ : Fin k) (_ : Fin n) => (0 : Int)) = fun _ _ => 0 := by
  funext i j
  simp [mmul, finSum_zero]

theorem mmul_scalar_left {m k n : Nat} (c : Int) (A : IMat m k) (B : IMat k n) :
    mmul (fun i t => c * A i t) B = fun i j => c * mmul A B i j := by
  funext i j
  simp only [mmul]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro t
  exact Int.mul_assoc _ _ _

theorem block_lift_sym {r q m d : Nat}
    (M : Fin q → IMat m d) (S : IMat d d)
    (hSsym : mSym S) (pi : Fin r → Fin r → Fin q) :
    let B : Fin r → Fin r → IMat m m := fun i j =>
      if i = j then fun _ _ => 0 else mmul (mmul (M (pi i j)) S) (mtrans (M (pi j i)))
    ∀ (i j : Fin r) (u v : Fin m), B i j u v = B j i v u := by
  intro B i j u v
  by_cases hij : i = j
  · subst hij; simp [B]
  · have hji : j ≠ i := Ne.symm hij
    simp only [B, hij, hji, ite_false, mmul, mtrans]
    have h1 : ∀ s1 : Fin d,
        finSum (fun s0 : Fin d => M (pi i j) u s0 * S s0 s1) * M (pi j i) v s1 =
        finSum (fun s0 : Fin d => M (pi j i) v s1 * S s1 s0 * M (pi i j) u s0) := by
      intro s1
      rw [← finSum_mul_right]
      apply finSum_congr
      intro s0
      rw [hSsym s0 s1]
      rw [Int.mul_comm (M (pi i j) u s0 * S s1 s0), Int.mul_assoc, Int.mul_comm (M (pi i j) u s0),
          ← Int.mul_assoc]
    rw [finSum_congr h1, finSum_comm]
    apply finSum_congr
    intro s0
    rw [finSum_mul_right]

theorem block_lift_square {r q m d : Nat}
    (M : Fin q → IMat m d) (S : IMat d d) (α β : Int)
    (hSsq : mmul S S = mscaleI d β)
    (hMorth : ∀ a b : Fin q, mmul (mtrans (M a)) (M b) = if a = b then mscaleI d α else fun _ _ => 0)
    (hMcomp : ∀ u v : Fin m, finSum (fun a : Fin q => mmul (M a) (mtrans (M a)) u v) = mscaleI m α u v)
    (pi : Fin r → Fin r → Fin q)
    (hpi_inj : ∀ i j k : Fin r, j ≠ i → k ≠ i → j ≠ k → pi i j ≠ pi i k)
    (hpi_sum : ∀ (i : Fin r) (f : Fin q → Int),
      finSum (fun j : Fin r => if j = i then 0 else f (pi i j)) = finSum f) :
    let B : Fin r → Fin r → IMat m m := fun i j =>
      if i = j then fun _ _ => 0 else mmul (mmul (M (pi i j)) S) (mtrans (M (pi j i)))
    ∀ (i k : Fin r) (u v : Fin m),
      finSum (fun j : Fin r => mmul (B i j) (B j k) u v) =
      if i = k then mscaleI m (α * α * β) u v else 0 := by
  intro B i k u v
  have hprod : ∀ j : Fin r, j ≠ i → j ≠ k →
      mmul (B i j) (B j k) =
      if i = k then fun x y => (α * β) * mmul (M (pi i j)) (mtrans (M (pi i j))) x y else fun _ _ => 0 := by
    intro j hji hjk
    have hij : i ≠ j := hji.symm
    simp only [B, hij, hjk, ite_false]
    -- Reassociate: ((M_a S) M_b^T) ((M_c S) M_d^T) = (M_a S) ((M_b^T M_c) (S M_d^T))
    rw [mmul_assoc (mmul (M (pi i j)) S) (mtrans (M (pi j i))),
        mmul_assoc (M (pi j k)) S (mtrans (M (pi k j))),
        ← mmul_assoc (mtrans (M (pi j i))) (M (pi j k)) (mmul S (mtrans (M (pi k j))))]
    rw [hMorth (pi j i) (pi j k)]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      rw [mmul_scaleI_left]
      -- Now: (M_a S) (α * (S M_a^T)) -> move α out, associate S * S = β I
      have hpull : mmul (mmul (M (pi i j)) S) (fun x y => α * mmul S (mtrans (M (pi i j))) x y) =
          fun x y => α * mmul (mmul (M (pi i j)) S) (mmul S (mtrans (M (pi i j)))) x y := by
        funext x y
        simp only [mmul]
        rw [← finSum_mul_left]
        apply finSum_congr
        intro t
        rw [Int.mul_left_comm]
      rw [hpull]
      have hss : mmul (mmul (M (pi i j)) S) (mmul S (mtrans (M (pi i j)))) =
          fun x y => β * mmul (M (pi i j)) (mtrans (M (pi i j))) x y := by
        rw [← mmul_assoc (mmul (M (pi i j)) S) S (mtrans (M (pi i j))),
            mmul_assoc (M (pi i j)) S S, hSsq, mmul_scaleI_right]
        funext x y
        simp only [mmul]
        rw [← finSum_mul_left]
        apply finSum_congr
        intro t
        rw [Int.mul_right_comm, Int.mul_comm _ β]
      rw [hss]
      funext x y
      rw [Int.mul_assoc]
    · have hne : pi j i ≠ pi j k := hpi_inj j i k hji.symm hjk.symm hik
      simp only [hik, hne, ite_false]
      rw [mmul_zero_left, mmul_zero_right]
  by_cases hik : i = k
  · subst hik
    have hterm : ∀ j : Fin r,
        mmul (B i j) (B j i) u v =
        if j = i then 0 else (α * β) * mmul (M (pi i j)) (mtrans (M (pi i j))) u v := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [B, mmul, finSum_zero]
      · have hp := congrFun (congrFun (hprod j hji hji) u) v
        simp [hji] at hp ⊢
        exact hp
    rw [finSum_congr hterm]
    rw [hpi_sum i (fun a => (α * β) * mmul (M a) (mtrans (M a)) u v)]
    rw [finSum_mul_left, hMcomp u v]
    simp only [ite_true, mscaleI]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]; rw [Int.mul_right_comm]
    · simp [huv]
  · simp only [hik, ite_false]
    have hzero : ∀ j : Fin r, mmul (B i j) (B j k) u v = 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [B, mmul, finSum_zero]
      · by_cases hjk : j = k
        · subst hjk; simp [B, mmul, finSum_zero]
        · have hp := congrFun (congrFun (hprod j hji hjk) u) v
          simp [hik] at hp
          exact hp
    rw [finSum_congr hzero, finSum_zero]

end MultipartiteTraceNorm
