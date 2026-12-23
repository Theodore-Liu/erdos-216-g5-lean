/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Basic

/-!
# W3: sign vectors of eight labelled points (for `conv5_of_ten`)

`idx8`/`tri8`/`bv8`/`signs8` are the eight-point versions of the blueprint's `idx`/`triB`/`bvOf`/
`signs5`; `sub5` restricts to five of the points, `pentOK` reads the ten orientations of a
pentagon off the sign vector.
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

/-- Barycentric identity: `det3 d a ·` is affine. -/
lemma det3_bary (d a u v t x : ℝ²) :
    det3 d a x * det3 u v t =
      det3 d a u * det3 v t x + det3 d a v * det3 t u x + det3 d a t * det3 u v x := by
  unfold det3; ring

/-- A point `a` with `u, v, t` strictly left of a line `d → a` through it is not strictly inside
the triangle `u v t`. -/
lemma not_inside_of_left {d a u v t : ℝ²} (hu : 0 < det3 d a u) (hv : 0 < det3 d a v)
    (ht : 0 < det3 d a t) : ¬ (0 < det3 u v a ∧ 0 < det3 v t a ∧ 0 < det3 t u a) := by
  rintro ⟨h1, h2, h3⟩
  have g := det3_bary d a u v t a
  have p1 := mul_pos hu h2
  have p2 := mul_pos hv h3
  have p3 := mul_pos ht h1
  simp only [det3_self_second, zero_mul] at g
  linarith only [g, p1, p2, p3]

/-- A line through a point `u` strictly inside the triangle `a b c` has not all vertices on its
left ... -/
lemma not_all_left {a b c u v : ℝ²} (h1 : 0 < det3 a b u) (h2 : 0 < det3 b c u)
    (h3 : 0 < det3 c a u) : ¬ (0 < det3 u v a ∧ 0 < det3 u v b ∧ 0 < det3 u v c) := by
  rintro ⟨k1, k2, k3⟩
  have g := det3_bary u v a b c u
  have p1 := mul_pos k1 h2
  have p2 := mul_pos k2 h3
  have p3 := mul_pos k3 h1
  simp only [det3_self_first, zero_mul] at g
  linarith only [g, p1, p2, p3]

/-- ... nor all on its right. -/
lemma not_all_right {a b c u v : ℝ²} (h1 : 0 < det3 a b u) (h2 : 0 < det3 b c u)
    (h3 : 0 < det3 c a u) : ¬ (det3 u v a < 0 ∧ det3 u v b < 0 ∧ det3 u v c < 0) := by
  rintro ⟨k1, k2, k3⟩
  have g := det3_bary u v a b c u
  have p1 := mul_neg_of_neg_of_pos k1 h2
  have p2 := mul_neg_of_neg_of_pos k2 h3
  have p3 := mul_neg_of_neg_of_pos k3 h1
  simp only [det3_self_first, zero_mul] at g
  linarith only [g, p1, p2, p3]

/-- Position of the sorted triple `i < j < k` of `Fin 8` among the 56 triples. -/
def idx8 (i j k : Fin 8) : Fin 56 :=
  ⟨(k.val * (k.val - 1) * (k.val - 2) / 6 + j.val * (j.val - 1) / 2 + i.val) % 56,
    Nat.mod_lt _ (by norm_num)⟩

/-- Orientation of an ordered triple, read off the sorted-triple vector. -/
def tri8 (b : Fin 56 → Bool) (i j k : Fin 8) : Bool :=
  if i < j then
    (if j < k then b (idx8 i j k) else if i < k then !b (idx8 i k j) else b (idx8 k i j))
  else
    (if i < k then !b (idx8 j i k) else if j < k then b (idx8 j k i) else !b (idx8 k j i))

/-- The sorted-triple vector of a ternary Boolean function on `Fin 8`. -/
abbrev bv8 (s : Fin 8 → Fin 8 → Fin 8 → Bool) : Fin 56 → Bool :=
  ![s 0 1 2, s 0 1 3, s 0 2 3, s 1 2 3, s 0 1 4, s 0 2 4, s 1 2 4, s 0 3 4, s 1 3 4, s 2 3 4, s 0 1 5, s 0 2 5, s 1 2 5, s 0 3 5, s 1 3 5, s 2 3 5, s 0 4 5, s 1 4 5, s 2 4 5, s 3 4 5, s 0 1 6, s 0 2 6, s 1 2 6, s 0 3 6, s 1 3 6, s 2 3 6, s 0 4 6, s 1 4 6, s 2 4 6, s 3 4 6, s 0 5 6, s 1 5 6, s 2 5 6, s 3 5 6, s 4 5 6, s 0 1 7, s 0 2 7, s 1 2 7, s 0 3 7, s 1 3 7, s 2 3 7, s 0 4 7, s 1 4 7, s 2 4 7, s 3 4 7, s 0 5 7, s 1 5 7, s 2 5 7, s 3 5 7, s 4 5 7, s 0 6 7, s 1 6 7, s 2 6 7, s 3 6 7, s 4 6 7, s 5 6 7]

lemma bv8_idx (s : Fin 8 → Fin 8 → Fin 8 → Bool) (a b c : Fin 8) (h1 : a < b) (h2 : b < c) :
    bv8 s (idx8 a b c) = s a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 <;> rfl

lemma tri8_bv8 (s : Fin 8 → Fin 8 → Fin 8 → Bool)
    (h12 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s j i k = !s i j k)
    (h23 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k j = !s i j k)
    (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tri8 (bv8 s) i j k = s i j k := by
  unfold tri8
  by_cases a : i < j
  · rw [ite_eq_left a]
    by_cases b : j < k
    · rw [ite_eq_left b, bv8_idx s i j k a b]
    · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
      rw [ite_eq_right b]
      by_cases c : i < k
      · rw [ite_eq_left c, bv8_idx s i k j c kj, h23 i j k hij hjk hik, Bool.not_not]
      · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
        rw [ite_eq_right c, bv8_idx s k i j ki a, h12 i k j hik (Ne.symm hjk) hij,
          h23 i j k hij hjk hik, Bool.not_not]
  · have ji : j < i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hij)
    rw [ite_eq_right a]
    by_cases c : i < k
    · rw [ite_eq_left c, bv8_idx s j i k ji c, h12 i j k hij hjk hik, Bool.not_not]
    · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
      rw [ite_eq_right c]
      by_cases b : j < k
      · rw [ite_eq_left b, bv8_idx s j k i b ki, h23 j i k (Ne.symm hij) hik hjk,
          h12 i j k hij hjk hik, Bool.not_not]
      · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
        rw [ite_eq_right b, bv8_idx s k j i kj ji, h12 j k i hjk (Ne.symm hik) (Ne.symm hij),
          h23 j i k (Ne.symm hij) hik hjk, h12 i j k hij hjk hik]
        simp

/-- The sign vector of eight real points. -/
noncomputable def signs8 (P : Fin 8 → ℝ²) : Fin 56 → Bool :=
  bv8 fun i j k => decide (0 < det3 (P i) (P j) (P k))

theorem tri8_signs8 (P : Fin 8 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tri8 (signs8 P) i j k = decide (0 < det3 (P i) (P j) (P k)) := by
  let s : Fin 8 → Fin 8 → Fin 8 → Bool := fun i j k => decide (0 < det3 (P i) (P j) (P k))
  have h12 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s j i k = !s i j k := by
    intro i j k hij hjk hik
    simp only [s]
    rw [det3_swap12]
    exact neg_dec (hD i j k hij hjk hik)
  have h23 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k j = !s i j k := by
    intro i j k hij hjk hik
    simp only [s]
    rw [det3_swap23]
    exact neg_dec (hD i j k hij hjk hik)
  exact tri8_bv8 s h12 h23 i j k hij hjk hik

/-- Restriction of a sign vector to five of the points (as a five-point sign vector). -/
def sub5 (v : Fin 56 → Bool) (σ : Fin 5 → Fin 8) : Fin 10 → Bool :=
  bvOf fun i j k => tri8 v (σ i) (σ j) (σ k)

lemma sub5_signs8 (P : Fin 8 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (σ : Fin 5 → Fin 8) (hσ : Function.Injective σ) :
    sub5 (signs8 P) σ = signs5 (P ∘ σ) := by
  have key : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      tri8 (signs8 P) (σ i) (σ j) (σ k) = decide (0 < det3 (P (σ i)) (P (σ j)) (P (σ k))) :=
    fun i j k hij hjk hik => tri8_signs8 P hD _ _ _ (hσ.ne hij) (hσ.ne hjk) (hσ.ne hik)
  funext t
  fin_cases t <;> simp (disch := decide) only [sub5, signs5, bvOf, key, Function.comp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]

/-- `GPb` holds for every five-point restriction of the real sign vector. -/
theorem gp_sub5 (P : Fin 8 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (σ : Fin 5 → Fin 8) (hσ : Function.Injective σ) : GPb (sub5 (signs8 P) σ) = true := by
  rw [sub5_signs8 P hD σ hσ]
  exact gp_signs5 (P ∘ σ) fun i j k hij hjk hik =>
    hD _ _ _ (hσ.ne hij) (hσ.ne hjk) (hσ.ne hik)

/-- The ten orientations of the pentagon `σ 0 … σ 4` (in this order) are positive and the five
indices are distinct. -/
def pentOK (v : Fin 56 → Bool) (σ : Fin 5 → Fin 8) : Bool :=
  (σ 0 != σ 1) && (σ 0 != σ 2) && (σ 0 != σ 3) && (σ 0 != σ 4) && (σ 1 != σ 2) &&
  (σ 1 != σ 3) && (σ 1 != σ 4) && (σ 2 != σ 3) && (σ 2 != σ 4) && (σ 3 != σ 4) &&
  tri8 v (σ 0) (σ 1) (σ 2) && tri8 v (σ 0) (σ 1) (σ 3) && tri8 v (σ 0) (σ 1) (σ 4) &&
  tri8 v (σ 0) (σ 2) (σ 3) && tri8 v (σ 0) (σ 2) (σ 4) && tri8 v (σ 0) (σ 3) (σ 4) &&
  tri8 v (σ 1) (σ 2) (σ 3) && tri8 v (σ 1) (σ 2) (σ 4) && tri8 v (σ 1) (σ 3) (σ 4) &&
  tri8 v (σ 2) (σ 3) (σ 4)

theorem conv5_of_pentOK (P : Fin 8 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (σ : Fin 5 → Fin 8) (h : pentOK (signs8 P) σ = true) :
    Function.Injective σ ∧ Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  simp only [pentOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩,
    t012⟩, t013⟩, t014⟩, t023⟩, t024⟩, t034⟩, t123⟩, t124⟩, t134⟩, t234⟩ := h
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij ‹_› |
      exact absurd hij.symm ‹_›
  · rw [tri8_signs8 P hD _ _ _ d01 d12 d02] at t012
    rw [tri8_signs8 P hD _ _ _ d01 d13 d03] at t013
    rw [tri8_signs8 P hD _ _ _ d01 d14 d04] at t014
    rw [tri8_signs8 P hD _ _ _ d02 d23 d03] at t023
    rw [tri8_signs8 P hD _ _ _ d02 d24 d04] at t024
    rw [tri8_signs8 P hD _ _ _ d03 d34 d04] at t034
    rw [tri8_signs8 P hD _ _ _ d12 d23 d13] at t123
    rw [tri8_signs8 P hD _ _ _ d12 d24 d14] at t124
    rw [tri8_signs8 P hD _ _ _ d13 d34 d14] at t134
    rw [tri8_signs8 P hD _ _ _ d23 d34 d24] at t234
    simp only [decide_eq_true_eq] at t012 t013 t014 t023 t024 t034 t123 t124 t134 t234
    exact ⟨t012, t013, t014, t023, t024, t034, t123, t124, t134, t234⟩

/-- Sorted triples among the first `n` points have index below `C(n,3)`. -/
lemma idx8_lt6 : ∀ i j k : Fin 8, i < j → j < k → k.val < 6 → (idx8 i j k).val < 20 := by
  decide

lemma idx8_lt7 : ∀ i j k : Fin 8, i < j → j < k → k.val < 7 → (idx8 i j k).val < 35 := by
  decide

lemma tri8_congr {v v' : Fin 56 → Bool} {m n : ℕ}
    (hidx : ∀ i j k : Fin 8, i < j → j < k → k.val < n → (idx8 i j k).val < m)
    (h : ∀ t : Fin 56, t.val < m → v t = v' t) {i j k : Fin 8}
    (hi : i.val < n) (hj : j.val < n) (hk : k.val < n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : tri8 v i j k = tri8 v' i j k := by
  unfold tri8
  by_cases a : i < j
  · rw [ite_eq_left a, ite_eq_left a]
    by_cases b : j < k
    · rw [ite_eq_left b, ite_eq_left b, h _ (hidx _ _ _ a b hk)]
    · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
      rw [ite_eq_right b, ite_eq_right b]
      by_cases c : i < k
      · rw [ite_eq_left c, ite_eq_left c, h _ (hidx _ _ _ c kj hj)]
      · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
        rw [ite_eq_right c, ite_eq_right c, h _ (hidx _ _ _ ki a hj)]
  · have ji : j < i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hij)
    rw [ite_eq_right a, ite_eq_right a]
    by_cases c : i < k
    · rw [ite_eq_left c, ite_eq_left c, h _ (hidx _ _ _ ji c hk)]
    · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
      rw [ite_eq_right c, ite_eq_right c]
      by_cases b : j < k
      · rw [ite_eq_left b, ite_eq_left b, h _ (hidx _ _ _ b ki hi)]
      · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
        rw [ite_eq_right b, ite_eq_right b, h _ (hidx _ _ _ kj ji hi)]

/-- A pentagon certificate transfers to a sign vector agreeing on the relevant triples. -/
lemma pentOK_of_congr {v v' : Fin 56 → Bool} {m n : ℕ}
    (hidx : ∀ i j k : Fin 8, i < j → j < k → k.val < n → (idx8 i j k).val < m)
    (hv : ∀ t : Fin 56, t.val < m → v t = v' t) {σ : Fin 5 → Fin 8} (hσ : ∀ i, (σ i).val < n)
    (h : pentOK v σ = true) : pentOK v' σ = true := by
  simp only [pentOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩,
    t012⟩, t013⟩, t014⟩, t023⟩, t024⟩, t034⟩, t123⟩, t124⟩, t134⟩, t234⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d01 d12 d02]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d01 d13 d03]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d01 d14 d04]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d02 d23 d03]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d02 d24 d04]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d03 d34 d04]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d12 d23 d13]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d12 d24 d14]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d13 d34 d14]
  · rwa [← tri8_congr hidx hv (hσ _) (hσ _) (hσ _) d23 d34 d24]

lemma sub5_congr {v v' : Fin 56 → Bool} {m n : ℕ}
    (hidx : ∀ i j k : Fin 8, i < j → j < k → k.val < n → (idx8 i j k).val < m)
    (h : ∀ t : Fin 56, t.val < m → v t = v' t) {σ : Fin 5 → Fin 8} (hσ : ∀ i, (σ i).val < n)
    (hinj : Function.Injective σ) : sub5 v σ = sub5 v' σ := by
  have key : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      tri8 v (σ i) (σ j) (σ k) = tri8 v' (σ i) (σ j) (σ k) :=
    fun i j k hij hjk hik =>
      tri8_congr hidx h (hσ _) (hσ _) (hσ _) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
  funext t
  fin_cases t <;> simp (disch := decide) only [sub5, bvOf, key, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val, Fin.isValue,
    Fin.mk_one, Fin.reduceFinMk]

/-- Three real signs are not all equal when the three reals are not all positive and not all
negative. -/
lemma bothSides_of {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h1 : ¬ (0 < A ∧ 0 < B ∧ 0 < C)) (h2 : ¬ (A < 0 ∧ B < 0 ∧ C < 0)) :
    (!((decide (0 < A) == decide (0 < B)) && (decide (0 < B) == decide (0 < C)))) = true := by
  rcases lt_or_gt_of_ne hA with a | a <;> rcases lt_or_gt_of_ne hB with b | b <;>
    rcases lt_or_gt_of_ne hC with c | c <;> simp_all [lt_asymm]

end Erdos216.G5
