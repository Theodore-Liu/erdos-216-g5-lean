/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.SignVectors8

/-!
# W3: sign vectors of nine labelled points (for the `(3,4,2)` opposite-sector case)
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

/-- Position of the sorted triple `i < j < k` of `Fin 9` among the 56 triples. -/
def idx9 (i j k : Fin 9) : Fin 84 :=
  ⟨(k.val * (k.val - 1) * (k.val - 2) / 6 + j.val * (j.val - 1) / 2 + i.val) % 84,
    Nat.mod_lt _ (by norm_num)⟩

/-- Orientation of an ordered triple, read off the sorted-triple vector. -/
def tri9 (b : Fin 84 → Bool) (i j k : Fin 9) : Bool :=
  if i < j then
    (if j < k then b (idx9 i j k) else if i < k then !b (idx9 i k j) else b (idx9 k i j))
  else
    (if i < k then !b (idx9 j i k) else if j < k then b (idx9 j k i) else !b (idx9 k j i))

/-- The sorted-triple vector of a ternary Boolean function on `Fin 9`. -/
abbrev bv9 (s : Fin 9 → Fin 9 → Fin 9 → Bool) : Fin 84 → Bool :=
  ![s 0 1 2, s 0 1 3, s 0 2 3, s 1 2 3, s 0 1 4, s 0 2 4, s 1 2 4, s 0 3 4, s 1 3 4, s 2 3 4, s 0 1 5, s 0 2 5, s 1 2 5, s 0 3 5, s 1 3 5, s 2 3 5, s 0 4 5, s 1 4 5, s 2 4 5, s 3 4 5, s 0 1 6, s 0 2 6, s 1 2 6, s 0 3 6, s 1 3 6, s 2 3 6, s 0 4 6, s 1 4 6, s 2 4 6, s 3 4 6, s 0 5 6, s 1 5 6, s 2 5 6, s 3 5 6, s 4 5 6, s 0 1 7, s 0 2 7, s 1 2 7, s 0 3 7, s 1 3 7, s 2 3 7, s 0 4 7, s 1 4 7, s 2 4 7, s 3 4 7, s 0 5 7, s 1 5 7, s 2 5 7, s 3 5 7, s 4 5 7, s 0 6 7, s 1 6 7, s 2 6 7, s 3 6 7, s 4 6 7, s 5 6 7, s 0 1 8, s 0 2 8, s 1 2 8, s 0 3 8, s 1 3 8, s 2 3 8, s 0 4 8, s 1 4 8, s 2 4 8, s 3 4 8, s 0 5 8, s 1 5 8, s 2 5 8, s 3 5 8, s 4 5 8, s 0 6 8, s 1 6 8, s 2 6 8, s 3 6 8, s 4 6 8, s 5 6 8, s 0 7 8, s 1 7 8, s 2 7 8, s 3 7 8, s 4 7 8, s 5 7 8, s 6 7 8]

set_option maxRecDepth 8000 in
lemma bv9_idx (s : Fin 9 → Fin 9 → Fin 9 → Bool) (a b c : Fin 9) (h1 : a < b) (h2 : b < c) :
    bv9 s (idx9 a b c) = s a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 <;> rfl

lemma tri9_bv9 (s : Fin 9 → Fin 9 → Fin 9 → Bool)
    (h12 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s j i k = !s i j k)
    (h23 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k j = !s i j k)
    (i j k : Fin 9) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tri9 (bv9 s) i j k = s i j k := by
  unfold tri9
  by_cases a : i < j
  · rw [ite_eq_left a]
    by_cases b : j < k
    · rw [ite_eq_left b, bv9_idx s i j k a b]
    · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
      rw [ite_eq_right b]
      by_cases c : i < k
      · rw [ite_eq_left c, bv9_idx s i k j c kj, h23 i j k hij hjk hik, Bool.not_not]
      · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
        rw [ite_eq_right c, bv9_idx s k i j ki a, h12 i k j hik (Ne.symm hjk) hij,
          h23 i j k hij hjk hik, Bool.not_not]
  · have ji : j < i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hij)
    rw [ite_eq_right a]
    by_cases c : i < k
    · rw [ite_eq_left c, bv9_idx s j i k ji c, h12 i j k hij hjk hik, Bool.not_not]
    · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
      rw [ite_eq_right c]
      by_cases b : j < k
      · rw [ite_eq_left b, bv9_idx s j k i b ki, h23 j i k (Ne.symm hij) hik hjk,
          h12 i j k hij hjk hik, Bool.not_not]
      · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
        rw [ite_eq_right b, bv9_idx s k j i kj ji, h12 j k i hjk (Ne.symm hik) (Ne.symm hij),
          h23 j i k (Ne.symm hij) hik hjk, h12 i j k hij hjk hik]
        simp

/-- The sign vector of eight real points. -/
noncomputable def signs9 (P : Fin 9 → ℝ²) : Fin 84 → Bool :=
  bv9 fun i j k => decide (0 < det3 (P i) (P j) (P k))

theorem tri9_signs9 (P : Fin 9 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (i j k : Fin 9) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tri9 (signs9 P) i j k = decide (0 < det3 (P i) (P j) (P k)) := by
  let s : Fin 9 → Fin 9 → Fin 9 → Bool := fun i j k => decide (0 < det3 (P i) (P j) (P k))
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
  exact tri9_bv9 s h12 h23 i j k hij hjk hik

/-- Restriction of a sign vector to five of the points (as a five-point sign vector). -/
def sub5n (v : Fin 84 → Bool) (σ : Fin 5 → Fin 9) : Fin 10 → Bool :=
  bvOf fun i j k => tri9 v (σ i) (σ j) (σ k)

lemma sub5n_signs9 (P : Fin 9 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (σ : Fin 5 → Fin 9) (hσ : Function.Injective σ) :
    sub5n (signs9 P) σ = signs5 (P ∘ σ) := by
  have key : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      tri9 (signs9 P) (σ i) (σ j) (σ k) = decide (0 < det3 (P (σ i)) (P (σ j)) (P (σ k))) :=
    fun i j k hij hjk hik => tri9_signs9 P hD _ _ _ (hσ.ne hij) (hσ.ne hjk) (hσ.ne hik)
  funext t
  fin_cases t <;> simp (disch := decide) only [sub5n, signs5, bvOf, key, Function.comp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.reduceFinMk]

/-- `GPb` holds for every five-point restriction of the real sign vector. -/
theorem gp_sub5n (P : Fin 9 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (σ : Fin 5 → Fin 9) (hσ : Function.Injective σ) : GPb (sub5n (signs9 P) σ) = true := by
  rw [sub5n_signs9 P hD σ hσ]
  exact gp_signs5 (P ∘ σ) fun i j k hij hjk hik =>
    hD _ _ _ (hσ.ne hij) (hσ.ne hjk) (hσ.ne hik)

/-- The ten orientations of the pentagon `σ 0 … σ 4` (in this order) are positive and the five
indices are distinct. -/
def pentOK9 (v : Fin 84 → Bool) (σ : Fin 5 → Fin 9) : Bool :=
  (σ 0 != σ 1) && (σ 0 != σ 2) && (σ 0 != σ 3) && (σ 0 != σ 4) && (σ 1 != σ 2) &&
  (σ 1 != σ 3) && (σ 1 != σ 4) && (σ 2 != σ 3) && (σ 2 != σ 4) && (σ 3 != σ 4) &&
  tri9 v (σ 0) (σ 1) (σ 2) && tri9 v (σ 0) (σ 1) (σ 3) && tri9 v (σ 0) (σ 1) (σ 4) &&
  tri9 v (σ 0) (σ 2) (σ 3) && tri9 v (σ 0) (σ 2) (σ 4) && tri9 v (σ 0) (σ 3) (σ 4) &&
  tri9 v (σ 1) (σ 2) (σ 3) && tri9 v (σ 1) (σ 2) (σ 4) && tri9 v (σ 1) (σ 3) (σ 4) &&
  tri9 v (σ 2) (σ 3) (σ 4)

theorem conv5_of_pentOK9 (P : Fin 9 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (σ : Fin 5 → Fin 9) (h : pentOK9 (signs9 P) σ = true) :
    Function.Injective σ ∧ Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  simp only [pentOK9, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩,
    t012⟩, t013⟩, t014⟩, t023⟩, t024⟩, t034⟩, t123⟩, t124⟩, t134⟩, t234⟩ := h
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij ‹_› |
      exact absurd hij.symm ‹_›
  · rw [tri9_signs9 P hD _ _ _ d01 d12 d02] at t012
    rw [tri9_signs9 P hD _ _ _ d01 d13 d03] at t013
    rw [tri9_signs9 P hD _ _ _ d01 d14 d04] at t014
    rw [tri9_signs9 P hD _ _ _ d02 d23 d03] at t023
    rw [tri9_signs9 P hD _ _ _ d02 d24 d04] at t024
    rw [tri9_signs9 P hD _ _ _ d03 d34 d04] at t034
    rw [tri9_signs9 P hD _ _ _ d12 d23 d13] at t123
    rw [tri9_signs9 P hD _ _ _ d12 d24 d14] at t124
    rw [tri9_signs9 P hD _ _ _ d13 d34 d14] at t134
    rw [tri9_signs9 P hD _ _ _ d23 d34 d24] at t234
    simp only [decide_eq_true_eq] at t012 t013 t014 t023 t024 t034 t123 t124 t134 t234
    exact ⟨t012, t013, t014, t023, t024, t034, t123, t124, t134, t234⟩

/-- Sorted triples among the first `n` points have index below `C(n,3)`. -/
lemma idx9_lt8 : ∀ i j k : Fin 9, i < j → j < k → k.val < 8 → (idx9 i j k).val < 56 := by
  decide

lemma idx9_lt7 : ∀ i j k : Fin 9, i < j → j < k → k.val < 7 → (idx9 i j k).val < 35 := by
  decide

lemma tri9_congr {v v' : Fin 84 → Bool} {m n : ℕ}
    (hidx : ∀ i j k : Fin 9, i < j → j < k → k.val < n → (idx9 i j k).val < m)
    (h : ∀ t : Fin 84, t.val < m → v t = v' t) {i j k : Fin 9}
    (hi : i.val < n) (hj : j.val < n) (hk : k.val < n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : tri9 v i j k = tri9 v' i j k := by
  unfold tri9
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
lemma pentOK9_of_congr {v v' : Fin 84 → Bool} {m n : ℕ}
    (hidx : ∀ i j k : Fin 9, i < j → j < k → k.val < n → (idx9 i j k).val < m)
    (hv : ∀ t : Fin 84, t.val < m → v t = v' t) {σ : Fin 5 → Fin 9} (hσ : ∀ i, (σ i).val < n)
    (h : pentOK9 v σ = true) : pentOK9 v' σ = true := by
  simp only [pentOK9, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩,
    t012⟩, t013⟩, t014⟩, t023⟩, t024⟩, t034⟩, t123⟩, t124⟩, t134⟩, t234⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d04⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d01 d12 d02]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d01 d13 d03]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d01 d14 d04]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d02 d23 d03]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d02 d24 d04]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d03 d34 d04]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d12 d23 d13]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d12 d24 d14]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d13 d34 d14]
  · rwa [← tri9_congr hidx hv (hσ _) (hσ _) (hσ _) d23 d34 d24]

lemma sub5n_congr {v v' : Fin 84 → Bool} {m n : ℕ}
    (hidx : ∀ i j k : Fin 9, i < j → j < k → k.val < n → (idx9 i j k).val < m)
    (h : ∀ t : Fin 84, t.val < m → v t = v' t) {σ : Fin 5 → Fin 9} (hσ : ∀ i, (σ i).val < n)
    (hinj : Function.Injective σ) : sub5n v σ = sub5n v' σ := by
  have key : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      tri9 v (σ i) (σ j) (σ k) = tri9 v' (σ i) (σ j) (σ k) :=
    fun i j k hij hjk hik =>
      tri9_congr hidx h (hσ _) (hσ _) (hσ _) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
  funext t
  fin_cases t <;> simp (disch := decide) only [sub5n, bvOf, key, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val, Fin.isValue,
    Fin.mk_one, Fin.reduceFinMk]

/-- Congruence of `tri9` reads for indices satisfying a predicate `Q`. -/
lemma tri9_congrP {v v' : Fin 84 → Bool} {m : ℕ} {Q : Fin 9 → Prop}
    (hidx : ∀ i j k : Fin 9, i < j → j < k → Q i → Q j → Q k → (idx9 i j k).val < m)
    (h : ∀ t : Fin 84, t.val < m → v t = v' t) {i j k : Fin 9}
    (hi : Q i) (hj : Q j) (hk : Q k)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : tri9 v i j k = tri9 v' i j k := by
  unfold tri9
  by_cases a : i < j
  · rw [ite_eq_left a, ite_eq_left a]
    by_cases b : j < k
    · rw [ite_eq_left b, ite_eq_left b, h _ (hidx _ _ _ a b hi hj hk)]
    · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
      rw [ite_eq_right b, ite_eq_right b]
      by_cases c : i < k
      · rw [ite_eq_left c, ite_eq_left c, h _ (hidx _ _ _ c kj hi hk hj)]
      · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
        rw [ite_eq_right c, ite_eq_right c, h _ (hidx _ _ _ ki a hk hi hj)]
  · have ji : j < i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hij)
    rw [ite_eq_right a, ite_eq_right a]
    by_cases c : i < k
    · rw [ite_eq_left c, ite_eq_left c, h _ (hidx _ _ _ ji c hj hi hk)]
    · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
      rw [ite_eq_right c, ite_eq_right c]
      by_cases b : j < k
      · rw [ite_eq_left b, ite_eq_left b, h _ (hidx _ _ _ b ki hj hk hi)]
      · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
        rw [ite_eq_right b, ite_eq_right b, h _ (hidx _ _ _ kj ji hk hj hi)]

lemma sub5n_congrP {v v' : Fin 84 → Bool} {m : ℕ} {Q : Fin 9 → Prop}
    (hidx : ∀ i j k : Fin 9, i < j → j < k → Q i → Q j → Q k → (idx9 i j k).val < m)
    (h : ∀ t : Fin 84, t.val < m → v t = v' t) {σ : Fin 5 → Fin 9} (hσ : ∀ i, Q (σ i))
    (hinj : Function.Injective σ) : sub5n v σ = sub5n v' σ := by
  have key : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      tri9 v (σ i) (σ j) (σ k) = tri9 v' (σ i) (σ j) (σ k) :=
    fun i j k hij hjk hik =>
      tri9_congrP hidx h (hσ _) (hσ _) (hσ _) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)
  funext t
  fin_cases t <;> simp (disch := decide) only [sub5n, bvOf, key, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val, Fin.isValue,
    Fin.mk_one, Fin.reduceFinMk]

/-- Sorted triples among `{0,1,2,3,4,6}` have index below `30`. -/
lemma idx9_lt30 : ∀ i j k : Fin 9, i < j → j < k → (i.val < 5 ∨ i.val = 6) →
    (j.val < 5 ∨ j.val = 6) → (k.val < 5 ∨ k.val = 6) → (idx9 i j k).val < 30 := by
  decide

end Erdos216.G5
