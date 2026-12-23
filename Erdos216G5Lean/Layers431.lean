/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.HullCases

/-!
# W3: the `(4,3,≥1)` case of `conv5_of_ten`
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem wedge_tri_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b2 && !b1) = true → ((b4 && !b5) || (b5 && !b7) || (b7 && !b4)) = true := by
  decide +kernel

theorem wedge_tri (z p q r x : ℝ²)
    (n012 : det3 z p q ≠ 0) (n013 : det3 z p r ≠ 0) (n023 : det3 z q r ≠ 0) (n123 : det3 p q r ≠ 0) (n014 : det3 z p x ≠ 0)
    (n024 : det3 z q x ≠ 0) (n124 : det3 p q x ≠ 0) (n034 : det3 z r x ≠ 0) (n134 : det3 p r x ≠ 0) (n234 : det3 q r x ≠ 0)
    (h0 : 0 < det3 p q z)
    (h1 : 0 < det3 q r z)
    (h2 : 0 < det3 r p z)
    : (0 < det3 z p x ∧ det3 z q x < 0) ∨ (0 < det3 z q x ∧ det3 z r x < 0) ∨ (0 < det3 z r x ∧ det3 z p x < 0) := by
  have hGP := gp5_explicit z p q r x n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := wedge_tri_check _ _ _ _ _ _ _ _ _ _ hGP
  have q120 : det3 p q z = det3 z p q := by unfold det3; ring
  have q230 : det3 q r z = det3 z q r := by unfold det3; ring
  have q310 : det3 r p z = -det3 z p r := by unfold det3; ring
  have f0 : decide (0 < det3 z p q) = true := decide_eq_true (by linarith only [h0, q120])
  have f1 : decide (0 < det3 z q r) = true := decide_eq_true (by linarith only [h1, q230])
  have f2 : decide (0 < det3 z p r) = false := decide_eq_false (fun hc => by linarith only [h2, q310, hc])
  have hC := hQ (by rw [f0, f1, f2]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  rcases hC with ((⟨c0_0, c0_1⟩ | ⟨c1_0, c1_1⟩) | ⟨c2_0, c2_1⟩)
  · exact Or.inl ⟨of_decide_eq_true c0_0, (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n024)⟩
  · exact Or.inr (Or.inl ⟨of_decide_eq_true c1_0, (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_1)) n034)⟩)
  · exact Or.inr (Or.inr (⟨of_decide_eq_true c2_0, (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c2_1)) n014)⟩))

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem wedge_pent_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b1 && !b2 && b4 && !b5 && !(b1 && b3 && !b2) && !(!b1 && b2 && !b3) && !(b1 && !b8 && b7) && !(!b1 && !b7 && b8) && !(b2 && !b9 && b7) && !(!b2 && !b7 && b9) && !(b3 && !b9 && b8) && !(!b3 && !b8 && b9) && !(b4 && b6 && !b5) && !(!b4 && b5 && !b6) && !(b4 && b8 && !b7) && !(!b4 && b7 && !b8) && !(b5 && b9 && !b7) && !(!b5 && b7 && !b9) && !(b6 && b9 && !b8) && !(!b6 && b8 && !b9)) = true → ((b1 && b4 && b0 && b7 && !b2 && !b5 && b8 && !b3 && !b6 && b9) || (b4 && b1 && b0 && !b7 && !b5 && !b2 && !b8 && !b6 && !b3 && !b9)) = true := by
  decide +kernel

theorem wedge_pent (z u v x y : ℝ²)
    (n012 : det3 z u v ≠ 0) (n013 : det3 z u x ≠ 0) (n023 : det3 z v x ≠ 0) (n123 : det3 u v x ≠ 0) (n014 : det3 z u y ≠ 0)
    (n024 : det3 z v y ≠ 0) (n124 : det3 u v y ≠ 0) (n034 : det3 z x y ≠ 0) (n134 : det3 u x y ≠ 0) (n234 : det3 v x y ≠ 0)
    (h0 : 0 < det3 u v z)
    (h1 : 0 < det3 z u x)
    (h2 : det3 z v x < 0)
    (h3 : 0 < det3 z u y)
    (h4 : det3 z v y < 0)
    (h5 : ¬ (0 < det3 z u x ∧ 0 < det3 u v x ∧ 0 < det3 v z x))
    (h6 : ¬ (0 < det3 u z x ∧ 0 < det3 z v x ∧ 0 < det3 v u x))
    (h7 : ¬ (0 < det3 z u x ∧ 0 < det3 u y x ∧ 0 < det3 y z x))
    (h8 : ¬ (0 < det3 u z x ∧ 0 < det3 z y x ∧ 0 < det3 y u x))
    (h9 : ¬ (0 < det3 z v x ∧ 0 < det3 v y x ∧ 0 < det3 y z x))
    (h10 : ¬ (0 < det3 v z x ∧ 0 < det3 z y x ∧ 0 < det3 y v x))
    (h11 : ¬ (0 < det3 u v x ∧ 0 < det3 v y x ∧ 0 < det3 y u x))
    (h12 : ¬ (0 < det3 v u x ∧ 0 < det3 u y x ∧ 0 < det3 y v x))
    (h13 : ¬ (0 < det3 z u y ∧ 0 < det3 u v y ∧ 0 < det3 v z y))
    (h14 : ¬ (0 < det3 u z y ∧ 0 < det3 z v y ∧ 0 < det3 v u y))
    (h15 : ¬ (0 < det3 z u y ∧ 0 < det3 u x y ∧ 0 < det3 x z y))
    (h16 : ¬ (0 < det3 u z y ∧ 0 < det3 z x y ∧ 0 < det3 x u y))
    (h17 : ¬ (0 < det3 z v y ∧ 0 < det3 v x y ∧ 0 < det3 x z y))
    (h18 : ¬ (0 < det3 v z y ∧ 0 < det3 z x y ∧ 0 < det3 x v y))
    (h19 : ¬ (0 < det3 u v y ∧ 0 < det3 v x y ∧ 0 < det3 x u y))
    (h20 : ¬ (0 < det3 v u y ∧ 0 < det3 u x y ∧ 0 < det3 x v y))
    : Conv5 z u x y v ∨ Conv5 z u y x v := by
  have hGP := gp5_explicit z u v x y n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := wedge_pent_check _ _ _ _ _ _ _ _ _ _ hGP
  have q032 : det3 z x v = -det3 z v x := by unfold det3; ring
  have q042 : det3 z y v = -det3 z v y := by unfold det3; ring
  have q043 : det3 z y x = -det3 z x y := by unfold det3; ring
  have q103 : det3 u z x = -det3 z u x := by unfold det3; ring
  have q104 : det3 u z y = -det3 z u y := by unfold det3; ring
  have q120 : det3 u v z = det3 z u v := by unfold det3; ring
  have q132 : det3 u x v = -det3 u v x := by unfold det3; ring
  have q142 : det3 u y v = -det3 u v y := by unfold det3; ring
  have q143 : det3 u y x = -det3 u x y := by unfold det3; ring
  have q203 : det3 v z x = -det3 z v x := by unfold det3; ring
  have q204 : det3 v z y = -det3 z v y := by unfold det3; ring
  have q213 : det3 v u x = -det3 u v x := by unfold det3; ring
  have q214 : det3 v u y = -det3 u v y := by unfold det3; ring
  have q243 : det3 v y x = -det3 v x y := by unfold det3; ring
  have q304 : det3 x z y = -det3 z x y := by unfold det3; ring
  have q314 : det3 x u y = -det3 u x y := by unfold det3; ring
  have q324 : det3 x v y = -det3 v x y := by unfold det3; ring
  have q342 : det3 x y v = det3 v x y := by unfold det3; ring
  have q403 : det3 y z x = det3 z x y := by unfold det3; ring
  have q413 : det3 y u x = det3 u x y := by unfold det3; ring
  have q423 : det3 y v x = det3 v x y := by unfold det3; ring
  have q432 : det3 y x v = -det3 v x y := by unfold det3; ring
  have f0 : decide (0 < det3 z u v) = true := decide_eq_true (by linarith only [h0, q120])
  have f1 : decide (0 < det3 z u x) = true := decide_eq_true h1
  have f2 : decide (0 < det3 z v x) = false := decide_eq_false (not_lt.mpr h2.le)
  have f3 : decide (0 < det3 z u y) = true := decide_eq_true h3
  have f4 : decide (0 < det3 z v y) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : (decide (0 < det3 z u x) && decide (0 < det3 u v x) && !decide (0 < det3 z v x)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 z u x) && decide (0 < det3 u v x) && !decide (0 < det3 z v x)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h5 ⟨of_decide_eq_true hc0, of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n023, q203])⟩
    · exact hc
  have f6 : (!decide (0 < det3 z u x) && decide (0 < det3 z v x) && !decide (0 < det3 u v x)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 z u x) && decide (0 < det3 z v x) && !decide (0 < det3 u v x)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h6 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n013, q103]), of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n123, q213])⟩
    · exact hc
  have f7 : (decide (0 < det3 z u x) && !decide (0 < det3 u x y) && decide (0 < det3 z x y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 z u x) && !decide (0 < det3 u x y) && decide (0 < det3 z x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h7 ⟨of_decide_eq_true hc0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc1))) n134, q143]), (by linarith only [of_decide_eq_true hc2, q403])⟩
    · exact hc
  have f8 : (!decide (0 < det3 z u x) && !decide (0 < det3 z x y) && decide (0 < det3 u x y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 z u x) && !decide (0 < det3 z x y) && decide (0 < det3 u x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h8 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n013, q103]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc1))) n034, q043]), (by linarith only [of_decide_eq_true hc2, q413])⟩
    · exact hc
  have f9 : (decide (0 < det3 z v x) && !decide (0 < det3 v x y) && decide (0 < det3 z x y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 z v x) && !decide (0 < det3 v x y) && decide (0 < det3 z x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h9 ⟨of_decide_eq_true hc0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc1))) n234, q243]), (by linarith only [of_decide_eq_true hc2, q403])⟩
    · exact hc
  have f10 : (!decide (0 < det3 z v x) && !decide (0 < det3 z x y) && decide (0 < det3 v x y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 z v x) && !decide (0 < det3 z x y) && decide (0 < det3 v x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h10 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n023, q203]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc1))) n034, q043]), (by linarith only [of_decide_eq_true hc2, q423])⟩
    · exact hc
  have f11 : (decide (0 < det3 u v x) && !decide (0 < det3 v x y) && decide (0 < det3 u x y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 u v x) && !decide (0 < det3 v x y) && decide (0 < det3 u x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h11 ⟨of_decide_eq_true hc0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc1))) n234, q243]), (by linarith only [of_decide_eq_true hc2, q413])⟩
    · exact hc
  have f12 : (!decide (0 < det3 u v x) && !decide (0 < det3 u x y) && decide (0 < det3 v x y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 u v x) && !decide (0 < det3 u x y) && decide (0 < det3 v x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h12 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n123, q213]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc1))) n134, q143]), (by linarith only [of_decide_eq_true hc2, q423])⟩
    · exact hc
  have f13 : (decide (0 < det3 z u y) && decide (0 < det3 u v y) && !decide (0 < det3 z v y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 z u y) && decide (0 < det3 u v y) && !decide (0 < det3 z v y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h13 ⟨of_decide_eq_true hc0, of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n024, q204])⟩
    · exact hc
  have f14 : (!decide (0 < det3 z u y) && decide (0 < det3 z v y) && !decide (0 < det3 u v y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 z u y) && decide (0 < det3 z v y) && !decide (0 < det3 u v y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h14 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n014, q104]), of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n124, q214])⟩
    · exact hc
  have f15 : (decide (0 < det3 z u y) && decide (0 < det3 u x y) && !decide (0 < det3 z x y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 z u y) && decide (0 < det3 u x y) && !decide (0 < det3 z x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h15 ⟨of_decide_eq_true hc0, of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n034, q304])⟩
    · exact hc
  have f16 : (!decide (0 < det3 z u y) && decide (0 < det3 z x y) && !decide (0 < det3 u x y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 z u y) && decide (0 < det3 z x y) && !decide (0 < det3 u x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h16 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n014, q104]), of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n134, q314])⟩
    · exact hc
  have f17 : (decide (0 < det3 z v y) && decide (0 < det3 v x y) && !decide (0 < det3 z x y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 z v y) && decide (0 < det3 v x y) && !decide (0 < det3 z x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h17 ⟨of_decide_eq_true hc0, of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n034, q304])⟩
    · exact hc
  have f18 : (!decide (0 < det3 z v y) && decide (0 < det3 z x y) && !decide (0 < det3 v x y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 z v y) && decide (0 < det3 z x y) && !decide (0 < det3 v x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h18 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n024, q204]), of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n234, q324])⟩
    · exact hc
  have f19 : (decide (0 < det3 u v y) && decide (0 < det3 v x y) && !decide (0 < det3 u x y)) = false := by
    rcases Bool.eq_false_or_eq_true (decide (0 < det3 u v y) && decide (0 < det3 v x y) && !decide (0 < det3 u x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h19 ⟨of_decide_eq_true hc0, of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n134, q314])⟩
    · exact hc
  have f20 : (!decide (0 < det3 u v y) && decide (0 < det3 u x y) && !decide (0 < det3 v x y)) = false := by
    rcases Bool.eq_false_or_eq_true (!decide (0 < det3 u v y) && decide (0 < det3 u x y) && !decide (0 < det3 v x y)) with hc | hc
    · exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
      exact h20 ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc0))) n124, q214]), of_decide_eq_true hc1, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (Eq.mp (Bool.not_eq_true' _) hc2))) n234, q324])⟩
    · exact hc
  have hC := hQ (by rw [f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f0, f1, f2, f3, f4]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  rcases hC with (⟨⟨⟨⟨⟨⟨⟨⟨⟨c0_0, c0_1⟩, c0_2⟩, c0_3⟩, c0_4⟩, c0_5⟩, c0_6⟩, c0_7⟩, c0_8⟩, c0_9⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1_0, c1_1⟩, c1_2⟩, c1_3⟩, c1_4⟩, c1_5⟩, c1_6⟩, c1_7⟩, c1_8⟩, c1_9⟩)
  · exact Or.inl ⟨of_decide_eq_true c0_0, of_decide_eq_true c0_1, of_decide_eq_true c0_2, of_decide_eq_true c0_3, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_4)) n023, q032]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_5)) n024, q042]), of_decide_eq_true c0_6, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_7)) n123, q132]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_8)) n124, q142]), (by linarith only [of_decide_eq_true c0_9, q342])⟩
  · exact Or.inr (⟨of_decide_eq_true c1_0, of_decide_eq_true c1_1, of_decide_eq_true c1_2, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_3)) n034, q043]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_4)) n024, q042]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_5)) n023, q032]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_6)) n134, q143]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_7)) n124, q142]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_8)) n123, q132]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c1_9)) n234, q432])⟩)

/-- `x` with `u, v, t` strictly right of a line `d → x` through it is not strictly inside the
triangle `u v t`. -/
lemma not_inside_of_right {d a u v t : ℝ²} (hu : det3 d a u < 0) (hv : det3 d a v < 0)
    (ht : det3 d a t < 0) : ¬ (0 < det3 u v a ∧ 0 < det3 v t a ∧ 0 < det3 t u a) := by
  rintro ⟨h1, h2, h3⟩
  have g := det3_bary d a u v t a
  have p1 := mul_neg_of_neg_of_pos hu h2
  have p2 := mul_neg_of_neg_of_pos hv h3
  have p3 := mul_neg_of_neg_of_pos ht h1
  simp only [det3_self_second, zero_mul] at g
  linarith only [g, p1, p2, p3]

set_option maxHeartbeats 40000000 in
/-- The `(4,3,≥1)` case: hull quadrilateral `a b c d` (counter-clockwise), inner triangle
`p q r` (counter-clockwise) and a point `z` inside it; all of `p q r z` strictly inside the
quadrilateral.  Two of the four hull vertices lie in the same wedge at `z`. -/
theorem conv5_431 (a b c d p q r z : ℝ²)
    (hD : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k →
      det3 (![a, b, c, d, p, q, r, z] i) (![a, b, c, d, p, q, r, z] j)
        (![a, b, c, d, p, q, r, z] k) ≠ 0)
    (habc : 0 < det3 a b c) (habd : 0 < det3 a b d) (hacd : 0 < det3 a c d) (hbcd : 0 < det3 b c d)
    (hab_p : 0 < det3 a b p)
    (hab_q : 0 < det3 a b q)
    (hab_r : 0 < det3 a b r)
    (hab_z : 0 < det3 a b z)
    (hbc_p : 0 < det3 b c p)
    (hbc_q : 0 < det3 b c q)
    (hbc_r : 0 < det3 b c r)
    (hbc_z : 0 < det3 b c z)
    (hcd_p : 0 < det3 c d p)
    (hcd_q : 0 < det3 c d q)
    (hcd_r : 0 < det3 c d r)
    (hcd_z : 0 < det3 c d z)
    (hda_p : 0 < det3 d a p)
    (hda_q : 0 < det3 d a q)
    (hda_r : 0 < det3 d a r)
    (hda_z : 0 < det3 d a z)
    (hpqr : 0 < det3 p q r) (hpqz : 0 < det3 p q z) (hqrz : 0 < det3 q r z) (hrpz : 0 < det3 r p z) :
    HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
  have Lab : 0 < det3 d a b := (by
        have e : det3 d a b = det3 a b d := by unfold det3; ring
        linarith only [e, habd])
  have Lac : 0 < det3 d a c := (by
        have e : det3 d a c = det3 a c d := by unfold det3; ring
        linarith only [e, hacd])
  have Rac : det3 b a c < 0 := (by
        have e : det3 b a c = -det3 a b c := by unfold det3; ring
        linarith only [e, habc])
  have Rad : det3 b a d < 0 := (by
        have e : det3 b a d = -det3 a b d := by unfold det3; ring
        linarith only [e, habd])
  have Lap : 0 < det3 d a p := hda_p
  have Rap : det3 b a p < 0 := (by
        have e : det3 b a p = -det3 a b p := by unfold det3; ring
        linarith only [e, hab_p])
  have Laq : 0 < det3 d a q := hda_q
  have Raq : det3 b a q < 0 := (by
        have e : det3 b a q = -det3 a b q := by unfold det3; ring
        linarith only [e, hab_q])
  have Lar : 0 < det3 d a r := hda_r
  have Rar : det3 b a r < 0 := (by
        have e : det3 b a r = -det3 a b r := by unfold det3; ring
        linarith only [e, hab_r])
  have Laz : 0 < det3 d a z := hda_z
  have Raz : det3 b a z < 0 := (by
        have e : det3 b a z = -det3 a b z := by unfold det3; ring
        linarith only [e, hab_z])
  have Rba : det3 c b a < 0 := (by
        have e : det3 c b a = -det3 a b c := by unfold det3; ring
        linarith only [e, habc])
  have Lbc : 0 < det3 a b c := habc
  have Lbd : 0 < det3 a b d := habd
  have Rbd : det3 c b d < 0 := (by
        have e : det3 c b d = -det3 b c d := by unfold det3; ring
        linarith only [e, hbcd])
  have Lbp : 0 < det3 a b p := hab_p
  have Rbp : det3 c b p < 0 := (by
        have e : det3 c b p = -det3 b c p := by unfold det3; ring
        linarith only [e, hbc_p])
  have Lbq : 0 < det3 a b q := hab_q
  have Rbq : det3 c b q < 0 := (by
        have e : det3 c b q = -det3 b c q := by unfold det3; ring
        linarith only [e, hbc_q])
  have Lbr : 0 < det3 a b r := hab_r
  have Rbr : det3 c b r < 0 := (by
        have e : det3 c b r = -det3 b c r := by unfold det3; ring
        linarith only [e, hbc_r])
  have Lbz : 0 < det3 a b z := hab_z
  have Rbz : det3 c b z < 0 := (by
        have e : det3 c b z = -det3 b c z := by unfold det3; ring
        linarith only [e, hbc_z])
  have Lca : 0 < det3 b c a := (by
        have e : det3 b c a = det3 a b c := by unfold det3; ring
        linarith only [e, habc])
  have Rca : det3 d c a < 0 := (by
        have e : det3 d c a = -det3 a c d := by unfold det3; ring
        linarith only [e, hacd])
  have Rcb : det3 d c b < 0 := (by
        have e : det3 d c b = -det3 b c d := by unfold det3; ring
        linarith only [e, hbcd])
  have Lcd : 0 < det3 b c d := hbcd
  have Lcp : 0 < det3 b c p := hbc_p
  have Rcp : det3 d c p < 0 := (by
        have e : det3 d c p = -det3 c d p := by unfold det3; ring
        linarith only [e, hcd_p])
  have Lcq : 0 < det3 b c q := hbc_q
  have Rcq : det3 d c q < 0 := (by
        have e : det3 d c q = -det3 c d q := by unfold det3; ring
        linarith only [e, hcd_q])
  have Lcr : 0 < det3 b c r := hbc_r
  have Rcr : det3 d c r < 0 := (by
        have e : det3 d c r = -det3 c d r := by unfold det3; ring
        linarith only [e, hcd_r])
  have Lcz : 0 < det3 b c z := hbc_z
  have Rcz : det3 d c z < 0 := (by
        have e : det3 d c z = -det3 c d z := by unfold det3; ring
        linarith only [e, hcd_z])
  have Lda : 0 < det3 c d a := (by
        have e : det3 c d a = det3 a c d := by unfold det3; ring
        linarith only [e, hacd])
  have Ldb : 0 < det3 c d b := (by
        have e : det3 c d b = det3 b c d := by unfold det3; ring
        linarith only [e, hbcd])
  have Rdb : det3 a d b < 0 := (by
        have e : det3 a d b = -det3 a b d := by unfold det3; ring
        linarith only [e, habd])
  have Rdc : det3 a d c < 0 := (by
        have e : det3 a d c = -det3 a c d := by unfold det3; ring
        linarith only [e, hacd])
  have Ldp : 0 < det3 c d p := hcd_p
  have Rdp : det3 a d p < 0 := (by
        have e : det3 a d p = -det3 d a p := by unfold det3; ring
        linarith only [e, hda_p])
  have Ldq : 0 < det3 c d q := hcd_q
  have Rdq : det3 a d q < 0 := (by
        have e : det3 a d q = -det3 d a q := by unfold det3; ring
        linarith only [e, hda_q])
  have Ldr : 0 < det3 c d r := hcd_r
  have Rdr : det3 a d r < 0 := (by
        have e : det3 a d r = -det3 d a r := by unfold det3; ring
        linarith only [e, hda_r])
  have Ldz : 0 < det3 c d z := hcd_z
  have Rdz : det3 a d z < 0 := (by
        have e : det3 a d z = -det3 d a z := by unfold det3; ring
        linarith only [e, hda_z])
  have N012 : det3 a b c ≠ 0 := by
    simpa using hD 0 1 2 (by decide) (by decide) (by decide)
  have N013 : det3 a b d ≠ 0 := by
    simpa using hD 0 1 3 (by decide) (by decide) (by decide)
  have N014 : det3 a b p ≠ 0 := by
    simpa using hD 0 1 4 (by decide) (by decide) (by decide)
  have N015 : det3 a b q ≠ 0 := by
    simpa using hD 0 1 5 (by decide) (by decide) (by decide)
  have N016 : det3 a b r ≠ 0 := by
    simpa using hD 0 1 6 (by decide) (by decide) (by decide)
  have N017 : det3 a b z ≠ 0 := by
    simpa using hD 0 1 7 (by decide) (by decide) (by decide)
  have N023 : det3 a c d ≠ 0 := by
    simpa using hD 0 2 3 (by decide) (by decide) (by decide)
  have N024 : det3 a c p ≠ 0 := by
    simpa using hD 0 2 4 (by decide) (by decide) (by decide)
  have N025 : det3 a c q ≠ 0 := by
    simpa using hD 0 2 5 (by decide) (by decide) (by decide)
  have N026 : det3 a c r ≠ 0 := by
    simpa using hD 0 2 6 (by decide) (by decide) (by decide)
  have N027 : det3 a c z ≠ 0 := by
    simpa using hD 0 2 7 (by decide) (by decide) (by decide)
  have N034 : det3 a d p ≠ 0 := by
    simpa using hD 0 3 4 (by decide) (by decide) (by decide)
  have N035 : det3 a d q ≠ 0 := by
    simpa using hD 0 3 5 (by decide) (by decide) (by decide)
  have N036 : det3 a d r ≠ 0 := by
    simpa using hD 0 3 6 (by decide) (by decide) (by decide)
  have N037 : det3 a d z ≠ 0 := by
    simpa using hD 0 3 7 (by decide) (by decide) (by decide)
  have N045 : det3 a p q ≠ 0 := by
    simpa using hD 0 4 5 (by decide) (by decide) (by decide)
  have N046 : det3 a p r ≠ 0 := by
    simpa using hD 0 4 6 (by decide) (by decide) (by decide)
  have N047 : det3 a p z ≠ 0 := by
    simpa using hD 0 4 7 (by decide) (by decide) (by decide)
  have N056 : det3 a q r ≠ 0 := by
    simpa using hD 0 5 6 (by decide) (by decide) (by decide)
  have N057 : det3 a q z ≠ 0 := by
    simpa using hD 0 5 7 (by decide) (by decide) (by decide)
  have N067 : det3 a r z ≠ 0 := by
    simpa using hD 0 6 7 (by decide) (by decide) (by decide)
  have N123 : det3 b c d ≠ 0 := by
    simpa using hD 1 2 3 (by decide) (by decide) (by decide)
  have N124 : det3 b c p ≠ 0 := by
    simpa using hD 1 2 4 (by decide) (by decide) (by decide)
  have N125 : det3 b c q ≠ 0 := by
    simpa using hD 1 2 5 (by decide) (by decide) (by decide)
  have N126 : det3 b c r ≠ 0 := by
    simpa using hD 1 2 6 (by decide) (by decide) (by decide)
  have N127 : det3 b c z ≠ 0 := by
    simpa using hD 1 2 7 (by decide) (by decide) (by decide)
  have N134 : det3 b d p ≠ 0 := by
    simpa using hD 1 3 4 (by decide) (by decide) (by decide)
  have N135 : det3 b d q ≠ 0 := by
    simpa using hD 1 3 5 (by decide) (by decide) (by decide)
  have N136 : det3 b d r ≠ 0 := by
    simpa using hD 1 3 6 (by decide) (by decide) (by decide)
  have N137 : det3 b d z ≠ 0 := by
    simpa using hD 1 3 7 (by decide) (by decide) (by decide)
  have N145 : det3 b p q ≠ 0 := by
    simpa using hD 1 4 5 (by decide) (by decide) (by decide)
  have N146 : det3 b p r ≠ 0 := by
    simpa using hD 1 4 6 (by decide) (by decide) (by decide)
  have N147 : det3 b p z ≠ 0 := by
    simpa using hD 1 4 7 (by decide) (by decide) (by decide)
  have N156 : det3 b q r ≠ 0 := by
    simpa using hD 1 5 6 (by decide) (by decide) (by decide)
  have N157 : det3 b q z ≠ 0 := by
    simpa using hD 1 5 7 (by decide) (by decide) (by decide)
  have N167 : det3 b r z ≠ 0 := by
    simpa using hD 1 6 7 (by decide) (by decide) (by decide)
  have N234 : det3 c d p ≠ 0 := by
    simpa using hD 2 3 4 (by decide) (by decide) (by decide)
  have N235 : det3 c d q ≠ 0 := by
    simpa using hD 2 3 5 (by decide) (by decide) (by decide)
  have N236 : det3 c d r ≠ 0 := by
    simpa using hD 2 3 6 (by decide) (by decide) (by decide)
  have N237 : det3 c d z ≠ 0 := by
    simpa using hD 2 3 7 (by decide) (by decide) (by decide)
  have N245 : det3 c p q ≠ 0 := by
    simpa using hD 2 4 5 (by decide) (by decide) (by decide)
  have N246 : det3 c p r ≠ 0 := by
    simpa using hD 2 4 6 (by decide) (by decide) (by decide)
  have N247 : det3 c p z ≠ 0 := by
    simpa using hD 2 4 7 (by decide) (by decide) (by decide)
  have N256 : det3 c q r ≠ 0 := by
    simpa using hD 2 5 6 (by decide) (by decide) (by decide)
  have N257 : det3 c q z ≠ 0 := by
    simpa using hD 2 5 7 (by decide) (by decide) (by decide)
  have N267 : det3 c r z ≠ 0 := by
    simpa using hD 2 6 7 (by decide) (by decide) (by decide)
  have N345 : det3 d p q ≠ 0 := by
    simpa using hD 3 4 5 (by decide) (by decide) (by decide)
  have N346 : det3 d p r ≠ 0 := by
    simpa using hD 3 4 6 (by decide) (by decide) (by decide)
  have N347 : det3 d p z ≠ 0 := by
    simpa using hD 3 4 7 (by decide) (by decide) (by decide)
  have N356 : det3 d q r ≠ 0 := by
    simpa using hD 3 5 6 (by decide) (by decide) (by decide)
  have N357 : det3 d q z ≠ 0 := by
    simpa using hD 3 5 7 (by decide) (by decide) (by decide)
  have N367 : det3 d r z ≠ 0 := by
    simpa using hD 3 6 7 (by decide) (by decide) (by decide)
  have N456 : det3 p q r ≠ 0 := by
    simpa using hD 4 5 6 (by decide) (by decide) (by decide)
  have N457 : det3 p q z ≠ 0 := by
    simpa using hD 4 5 7 (by decide) (by decide) (by decide)
  have N467 : det3 p r z ≠ 0 := by
    simpa using hD 4 6 7 (by decide) (by decide) (by decide)
  have N567 : det3 q r z ≠ 0 := by
    simpa using hD 5 6 7 (by decide) (by decide) (by decide)
  have Hpqab : (0 < det3 z p a ∧ det3 z q a < 0) →
      (0 < det3 z p b ∧ det3 z q b < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z p q a b
        (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047) (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 p q a = det3 a p q by unfold det3; ring]; exact N045) (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147)
        (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157) (by rw [show det3 p q b = det3 b p q by unfold det3; ring]; exact N145) (by rw [show det3 z a b = det3 a b z by unfold det3; ring]; exact N017) (by rw [show det3 p a b = det3 a b p by unfold det3; ring]; exact N014) (by rw [show det3 q a b = det3 a b q by unfold det3; ring]; exact N015)
        hpqz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Laz Lap Laq) (not_inside_of_left Lap Laz Laq) (not_inside_of_left Laz Lap Lab) (not_inside_of_left Lap Laz Lab)
        (not_inside_of_left Laz Laq Lab) (not_inside_of_left Laq Laz Lab) (not_inside_of_left Lap Laq Lab) (not_inside_of_left Laq Lap Lab)
        (not_inside_of_right Rbz Rbp Rbq) (not_inside_of_right Rbp Rbz Rbq) (not_inside_of_right Rbz Rbp Rba) (not_inside_of_right Rbp Rbz Rba)
        (not_inside_of_right Rbz Rbq Rba) (not_inside_of_right Rbq Rbz Rba) (not_inside_of_right Rbp Rbq Rba) (not_inside_of_right Rbq Rbp Rba) with h | h
    · exact ⟨z, by simp, p, by simp, a, by simp, b, by simp, q, by simp, h⟩
    · exact ⟨z, by simp, p, by simp, b, by simp, a, by simp, q, by simp, h⟩
  have Hpqac : (0 < det3 z p a ∧ det3 z q a < 0) →
      (0 < det3 z p c ∧ det3 z q c < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z p q a c
        (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047) (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 p q a = det3 a p q by unfold det3; ring]; exact N045) (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247)
        (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257) (by rw [show det3 p q c = det3 c p q by unfold det3; ring]; exact N245) (by rw [show det3 z a c = det3 a c z by unfold det3; ring]; exact N027) (by rw [show det3 p a c = det3 a c p by unfold det3; ring]; exact N024) (by rw [show det3 q a c = det3 a c q by unfold det3; ring]; exact N025)
        hpqz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Laz Lap Laq) (not_inside_of_left Lap Laz Laq) (not_inside_of_left Laz Lap Lac) (not_inside_of_left Lap Laz Lac)
        (not_inside_of_left Laz Laq Lac) (not_inside_of_left Laq Laz Lac) (not_inside_of_left Lap Laq Lac) (not_inside_of_left Laq Lap Lac)
        (not_inside_of_left Lcz Lcp Lcq) (not_inside_of_left Lcp Lcz Lcq) (not_inside_of_left Lcz Lcp Lca) (not_inside_of_left Lcp Lcz Lca)
        (not_inside_of_left Lcz Lcq Lca) (not_inside_of_left Lcq Lcz Lca) (not_inside_of_left Lcp Lcq Lca) (not_inside_of_left Lcq Lcp Lca) with h | h
    · exact ⟨z, by simp, p, by simp, a, by simp, c, by simp, q, by simp, h⟩
    · exact ⟨z, by simp, p, by simp, c, by simp, a, by simp, q, by simp, h⟩
  have Hpqad : (0 < det3 z p a ∧ det3 z q a < 0) →
      (0 < det3 z p d ∧ det3 z q d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z p q a d
        (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047) (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 p q a = det3 a p q by unfold det3; ring]; exact N045) (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347)
        (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357) (by rw [show det3 p q d = det3 d p q by unfold det3; ring]; exact N345) (by rw [show det3 z a d = det3 a d z by unfold det3; ring]; exact N037) (by rw [show det3 p a d = det3 a d p by unfold det3; ring]; exact N034) (by rw [show det3 q a d = det3 a d q by unfold det3; ring]; exact N035)
        hpqz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_right Raz Rap Raq) (not_inside_of_right Rap Raz Raq) (not_inside_of_right Raz Rap Rad) (not_inside_of_right Rap Raz Rad)
        (not_inside_of_right Raz Raq Rad) (not_inside_of_right Raq Raz Rad) (not_inside_of_right Rap Raq Rad) (not_inside_of_right Raq Rap Rad)
        (not_inside_of_left Ldz Ldp Ldq) (not_inside_of_left Ldp Ldz Ldq) (not_inside_of_left Ldz Ldp Lda) (not_inside_of_left Ldp Ldz Lda)
        (not_inside_of_left Ldz Ldq Lda) (not_inside_of_left Ldq Ldz Lda) (not_inside_of_left Ldp Ldq Lda) (not_inside_of_left Ldq Ldp Lda) with h | h
    · exact ⟨z, by simp, p, by simp, a, by simp, d, by simp, q, by simp, h⟩
    · exact ⟨z, by simp, p, by simp, d, by simp, a, by simp, q, by simp, h⟩
  have Hpqbc : (0 < det3 z p b ∧ det3 z q b < 0) →
      (0 < det3 z p c ∧ det3 z q c < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z p q b c
        (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147) (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157) (by rw [show det3 p q b = det3 b p q by unfold det3; ring]; exact N145) (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247)
        (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257) (by rw [show det3 p q c = det3 c p q by unfold det3; ring]; exact N245) (by rw [show det3 z b c = det3 b c z by unfold det3; ring]; exact N127) (by rw [show det3 p b c = det3 b c p by unfold det3; ring]; exact N124) (by rw [show det3 q b c = det3 b c q by unfold det3; ring]; exact N125)
        hpqz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lbz Lbp Lbq) (not_inside_of_left Lbp Lbz Lbq) (not_inside_of_left Lbz Lbp Lbc) (not_inside_of_left Lbp Lbz Lbc)
        (not_inside_of_left Lbz Lbq Lbc) (not_inside_of_left Lbq Lbz Lbc) (not_inside_of_left Lbp Lbq Lbc) (not_inside_of_left Lbq Lbp Lbc)
        (not_inside_of_right Rcz Rcp Rcq) (not_inside_of_right Rcp Rcz Rcq) (not_inside_of_right Rcz Rcp Rcb) (not_inside_of_right Rcp Rcz Rcb)
        (not_inside_of_right Rcz Rcq Rcb) (not_inside_of_right Rcq Rcz Rcb) (not_inside_of_right Rcp Rcq Rcb) (not_inside_of_right Rcq Rcp Rcb) with h | h
    · exact ⟨z, by simp, p, by simp, b, by simp, c, by simp, q, by simp, h⟩
    · exact ⟨z, by simp, p, by simp, c, by simp, b, by simp, q, by simp, h⟩
  have Hpqbd : (0 < det3 z p b ∧ det3 z q b < 0) →
      (0 < det3 z p d ∧ det3 z q d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z p q b d
        (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147) (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157) (by rw [show det3 p q b = det3 b p q by unfold det3; ring]; exact N145) (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347)
        (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357) (by rw [show det3 p q d = det3 d p q by unfold det3; ring]; exact N345) (by rw [show det3 z b d = det3 b d z by unfold det3; ring]; exact N137) (by rw [show det3 p b d = det3 b d p by unfold det3; ring]; exact N134) (by rw [show det3 q b d = det3 b d q by unfold det3; ring]; exact N135)
        hpqz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lbz Lbp Lbq) (not_inside_of_left Lbp Lbz Lbq) (not_inside_of_left Lbz Lbp Lbd) (not_inside_of_left Lbp Lbz Lbd)
        (not_inside_of_left Lbz Lbq Lbd) (not_inside_of_left Lbq Lbz Lbd) (not_inside_of_left Lbp Lbq Lbd) (not_inside_of_left Lbq Lbp Lbd)
        (not_inside_of_left Ldz Ldp Ldq) (not_inside_of_left Ldp Ldz Ldq) (not_inside_of_left Ldz Ldp Ldb) (not_inside_of_left Ldp Ldz Ldb)
        (not_inside_of_left Ldz Ldq Ldb) (not_inside_of_left Ldq Ldz Ldb) (not_inside_of_left Ldp Ldq Ldb) (not_inside_of_left Ldq Ldp Ldb) with h | h
    · exact ⟨z, by simp, p, by simp, b, by simp, d, by simp, q, by simp, h⟩
    · exact ⟨z, by simp, p, by simp, d, by simp, b, by simp, q, by simp, h⟩
  have Hpqcd : (0 < det3 z p c ∧ det3 z q c < 0) →
      (0 < det3 z p d ∧ det3 z q d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z p q c d
        (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247) (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257) (by rw [show det3 p q c = det3 c p q by unfold det3; ring]; exact N245) (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347)
        (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357) (by rw [show det3 p q d = det3 d p q by unfold det3; ring]; exact N345) (by rw [show det3 z c d = det3 c d z by unfold det3; ring]; exact N237) (by rw [show det3 p c d = det3 c d p by unfold det3; ring]; exact N234) (by rw [show det3 q c d = det3 c d q by unfold det3; ring]; exact N235)
        hpqz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lcz Lcp Lcq) (not_inside_of_left Lcp Lcz Lcq) (not_inside_of_left Lcz Lcp Lcd) (not_inside_of_left Lcp Lcz Lcd)
        (not_inside_of_left Lcz Lcq Lcd) (not_inside_of_left Lcq Lcz Lcd) (not_inside_of_left Lcp Lcq Lcd) (not_inside_of_left Lcq Lcp Lcd)
        (not_inside_of_right Rdz Rdp Rdq) (not_inside_of_right Rdp Rdz Rdq) (not_inside_of_right Rdz Rdp Rdc) (not_inside_of_right Rdp Rdz Rdc)
        (not_inside_of_right Rdz Rdq Rdc) (not_inside_of_right Rdq Rdz Rdc) (not_inside_of_right Rdp Rdq Rdc) (not_inside_of_right Rdq Rdp Rdc) with h | h
    · exact ⟨z, by simp, p, by simp, c, by simp, d, by simp, q, by simp, h⟩
    · exact ⟨z, by simp, p, by simp, d, by simp, c, by simp, q, by simp, h⟩
  have Hqrab : (0 < det3 z q a ∧ det3 z r a < 0) →
      (0 < det3 z q b ∧ det3 z r b < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z q r a b
        (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 q r a = det3 a q r by unfold det3; ring]; exact N056) (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157)
        (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167) (by rw [show det3 q r b = det3 b q r by unfold det3; ring]; exact N156) (by rw [show det3 z a b = det3 a b z by unfold det3; ring]; exact N017) (by rw [show det3 q a b = det3 a b q by unfold det3; ring]; exact N015) (by rw [show det3 r a b = det3 a b r by unfold det3; ring]; exact N016)
        hqrz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Laz Laq Lar) (not_inside_of_left Laq Laz Lar) (not_inside_of_left Laz Laq Lab) (not_inside_of_left Laq Laz Lab)
        (not_inside_of_left Laz Lar Lab) (not_inside_of_left Lar Laz Lab) (not_inside_of_left Laq Lar Lab) (not_inside_of_left Lar Laq Lab)
        (not_inside_of_right Rbz Rbq Rbr) (not_inside_of_right Rbq Rbz Rbr) (not_inside_of_right Rbz Rbq Rba) (not_inside_of_right Rbq Rbz Rba)
        (not_inside_of_right Rbz Rbr Rba) (not_inside_of_right Rbr Rbz Rba) (not_inside_of_right Rbq Rbr Rba) (not_inside_of_right Rbr Rbq Rba) with h | h
    · exact ⟨z, by simp, q, by simp, a, by simp, b, by simp, r, by simp, h⟩
    · exact ⟨z, by simp, q, by simp, b, by simp, a, by simp, r, by simp, h⟩
  have Hqrac : (0 < det3 z q a ∧ det3 z r a < 0) →
      (0 < det3 z q c ∧ det3 z r c < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z q r a c
        (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 q r a = det3 a q r by unfold det3; ring]; exact N056) (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257)
        (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267) (by rw [show det3 q r c = det3 c q r by unfold det3; ring]; exact N256) (by rw [show det3 z a c = det3 a c z by unfold det3; ring]; exact N027) (by rw [show det3 q a c = det3 a c q by unfold det3; ring]; exact N025) (by rw [show det3 r a c = det3 a c r by unfold det3; ring]; exact N026)
        hqrz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Laz Laq Lar) (not_inside_of_left Laq Laz Lar) (not_inside_of_left Laz Laq Lac) (not_inside_of_left Laq Laz Lac)
        (not_inside_of_left Laz Lar Lac) (not_inside_of_left Lar Laz Lac) (not_inside_of_left Laq Lar Lac) (not_inside_of_left Lar Laq Lac)
        (not_inside_of_left Lcz Lcq Lcr) (not_inside_of_left Lcq Lcz Lcr) (not_inside_of_left Lcz Lcq Lca) (not_inside_of_left Lcq Lcz Lca)
        (not_inside_of_left Lcz Lcr Lca) (not_inside_of_left Lcr Lcz Lca) (not_inside_of_left Lcq Lcr Lca) (not_inside_of_left Lcr Lcq Lca) with h | h
    · exact ⟨z, by simp, q, by simp, a, by simp, c, by simp, r, by simp, h⟩
    · exact ⟨z, by simp, q, by simp, c, by simp, a, by simp, r, by simp, h⟩
  have Hqrad : (0 < det3 z q a ∧ det3 z r a < 0) →
      (0 < det3 z q d ∧ det3 z r d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z q r a d
        (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 q r a = det3 a q r by unfold det3; ring]; exact N056) (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357)
        (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367) (by rw [show det3 q r d = det3 d q r by unfold det3; ring]; exact N356) (by rw [show det3 z a d = det3 a d z by unfold det3; ring]; exact N037) (by rw [show det3 q a d = det3 a d q by unfold det3; ring]; exact N035) (by rw [show det3 r a d = det3 a d r by unfold det3; ring]; exact N036)
        hqrz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_right Raz Raq Rar) (not_inside_of_right Raq Raz Rar) (not_inside_of_right Raz Raq Rad) (not_inside_of_right Raq Raz Rad)
        (not_inside_of_right Raz Rar Rad) (not_inside_of_right Rar Raz Rad) (not_inside_of_right Raq Rar Rad) (not_inside_of_right Rar Raq Rad)
        (not_inside_of_left Ldz Ldq Ldr) (not_inside_of_left Ldq Ldz Ldr) (not_inside_of_left Ldz Ldq Lda) (not_inside_of_left Ldq Ldz Lda)
        (not_inside_of_left Ldz Ldr Lda) (not_inside_of_left Ldr Ldz Lda) (not_inside_of_left Ldq Ldr Lda) (not_inside_of_left Ldr Ldq Lda) with h | h
    · exact ⟨z, by simp, q, by simp, a, by simp, d, by simp, r, by simp, h⟩
    · exact ⟨z, by simp, q, by simp, d, by simp, a, by simp, r, by simp, h⟩
  have Hqrbc : (0 < det3 z q b ∧ det3 z r b < 0) →
      (0 < det3 z q c ∧ det3 z r c < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z q r b c
        (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157) (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167) (by rw [show det3 q r b = det3 b q r by unfold det3; ring]; exact N156) (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257)
        (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267) (by rw [show det3 q r c = det3 c q r by unfold det3; ring]; exact N256) (by rw [show det3 z b c = det3 b c z by unfold det3; ring]; exact N127) (by rw [show det3 q b c = det3 b c q by unfold det3; ring]; exact N125) (by rw [show det3 r b c = det3 b c r by unfold det3; ring]; exact N126)
        hqrz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lbz Lbq Lbr) (not_inside_of_left Lbq Lbz Lbr) (not_inside_of_left Lbz Lbq Lbc) (not_inside_of_left Lbq Lbz Lbc)
        (not_inside_of_left Lbz Lbr Lbc) (not_inside_of_left Lbr Lbz Lbc) (not_inside_of_left Lbq Lbr Lbc) (not_inside_of_left Lbr Lbq Lbc)
        (not_inside_of_right Rcz Rcq Rcr) (not_inside_of_right Rcq Rcz Rcr) (not_inside_of_right Rcz Rcq Rcb) (not_inside_of_right Rcq Rcz Rcb)
        (not_inside_of_right Rcz Rcr Rcb) (not_inside_of_right Rcr Rcz Rcb) (not_inside_of_right Rcq Rcr Rcb) (not_inside_of_right Rcr Rcq Rcb) with h | h
    · exact ⟨z, by simp, q, by simp, b, by simp, c, by simp, r, by simp, h⟩
    · exact ⟨z, by simp, q, by simp, c, by simp, b, by simp, r, by simp, h⟩
  have Hqrbd : (0 < det3 z q b ∧ det3 z r b < 0) →
      (0 < det3 z q d ∧ det3 z r d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z q r b d
        (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157) (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167) (by rw [show det3 q r b = det3 b q r by unfold det3; ring]; exact N156) (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357)
        (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367) (by rw [show det3 q r d = det3 d q r by unfold det3; ring]; exact N356) (by rw [show det3 z b d = det3 b d z by unfold det3; ring]; exact N137) (by rw [show det3 q b d = det3 b d q by unfold det3; ring]; exact N135) (by rw [show det3 r b d = det3 b d r by unfold det3; ring]; exact N136)
        hqrz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lbz Lbq Lbr) (not_inside_of_left Lbq Lbz Lbr) (not_inside_of_left Lbz Lbq Lbd) (not_inside_of_left Lbq Lbz Lbd)
        (not_inside_of_left Lbz Lbr Lbd) (not_inside_of_left Lbr Lbz Lbd) (not_inside_of_left Lbq Lbr Lbd) (not_inside_of_left Lbr Lbq Lbd)
        (not_inside_of_left Ldz Ldq Ldr) (not_inside_of_left Ldq Ldz Ldr) (not_inside_of_left Ldz Ldq Ldb) (not_inside_of_left Ldq Ldz Ldb)
        (not_inside_of_left Ldz Ldr Ldb) (not_inside_of_left Ldr Ldz Ldb) (not_inside_of_left Ldq Ldr Ldb) (not_inside_of_left Ldr Ldq Ldb) with h | h
    · exact ⟨z, by simp, q, by simp, b, by simp, d, by simp, r, by simp, h⟩
    · exact ⟨z, by simp, q, by simp, d, by simp, b, by simp, r, by simp, h⟩
  have Hqrcd : (0 < det3 z q c ∧ det3 z r c < 0) →
      (0 < det3 z q d ∧ det3 z r d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z q r c d
        (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257) (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267) (by rw [show det3 q r c = det3 c q r by unfold det3; ring]; exact N256) (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357)
        (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367) (by rw [show det3 q r d = det3 d q r by unfold det3; ring]; exact N356) (by rw [show det3 z c d = det3 c d z by unfold det3; ring]; exact N237) (by rw [show det3 q c d = det3 c d q by unfold det3; ring]; exact N235) (by rw [show det3 r c d = det3 c d r by unfold det3; ring]; exact N236)
        hqrz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lcz Lcq Lcr) (not_inside_of_left Lcq Lcz Lcr) (not_inside_of_left Lcz Lcq Lcd) (not_inside_of_left Lcq Lcz Lcd)
        (not_inside_of_left Lcz Lcr Lcd) (not_inside_of_left Lcr Lcz Lcd) (not_inside_of_left Lcq Lcr Lcd) (not_inside_of_left Lcr Lcq Lcd)
        (not_inside_of_right Rdz Rdq Rdr) (not_inside_of_right Rdq Rdz Rdr) (not_inside_of_right Rdz Rdq Rdc) (not_inside_of_right Rdq Rdz Rdc)
        (not_inside_of_right Rdz Rdr Rdc) (not_inside_of_right Rdr Rdz Rdc) (not_inside_of_right Rdq Rdr Rdc) (not_inside_of_right Rdr Rdq Rdc) with h | h
    · exact ⟨z, by simp, q, by simp, c, by simp, d, by simp, r, by simp, h⟩
    · exact ⟨z, by simp, q, by simp, d, by simp, c, by simp, r, by simp, h⟩
  have Hrpab : (0 < det3 z r a ∧ det3 z p a < 0) →
      (0 < det3 z r b ∧ det3 z p b < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z r p a b
        (by rw [show det3 z r p = -det3 p r z by unfold det3; ring]; exact neg_ne_zero.mpr N467) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047) (by rw [show det3 r p a = -det3 a p r by unfold det3; ring]; exact neg_ne_zero.mpr N046) (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167)
        (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147) (by rw [show det3 r p b = -det3 b p r by unfold det3; ring]; exact neg_ne_zero.mpr N146) (by rw [show det3 z a b = det3 a b z by unfold det3; ring]; exact N017) (by rw [show det3 r a b = det3 a b r by unfold det3; ring]; exact N016) (by rw [show det3 p a b = det3 a b p by unfold det3; ring]; exact N014)
        hrpz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Laz Lar Lap) (not_inside_of_left Lar Laz Lap) (not_inside_of_left Laz Lar Lab) (not_inside_of_left Lar Laz Lab)
        (not_inside_of_left Laz Lap Lab) (not_inside_of_left Lap Laz Lab) (not_inside_of_left Lar Lap Lab) (not_inside_of_left Lap Lar Lab)
        (not_inside_of_right Rbz Rbr Rbp) (not_inside_of_right Rbr Rbz Rbp) (not_inside_of_right Rbz Rbr Rba) (not_inside_of_right Rbr Rbz Rba)
        (not_inside_of_right Rbz Rbp Rba) (not_inside_of_right Rbp Rbz Rba) (not_inside_of_right Rbr Rbp Rba) (not_inside_of_right Rbp Rbr Rba) with h | h
    · exact ⟨z, by simp, r, by simp, a, by simp, b, by simp, p, by simp, h⟩
    · exact ⟨z, by simp, r, by simp, b, by simp, a, by simp, p, by simp, h⟩
  have Hrpac : (0 < det3 z r a ∧ det3 z p a < 0) →
      (0 < det3 z r c ∧ det3 z p c < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z r p a c
        (by rw [show det3 z r p = -det3 p r z by unfold det3; ring]; exact neg_ne_zero.mpr N467) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047) (by rw [show det3 r p a = -det3 a p r by unfold det3; ring]; exact neg_ne_zero.mpr N046) (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267)
        (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247) (by rw [show det3 r p c = -det3 c p r by unfold det3; ring]; exact neg_ne_zero.mpr N246) (by rw [show det3 z a c = det3 a c z by unfold det3; ring]; exact N027) (by rw [show det3 r a c = det3 a c r by unfold det3; ring]; exact N026) (by rw [show det3 p a c = det3 a c p by unfold det3; ring]; exact N024)
        hrpz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Laz Lar Lap) (not_inside_of_left Lar Laz Lap) (not_inside_of_left Laz Lar Lac) (not_inside_of_left Lar Laz Lac)
        (not_inside_of_left Laz Lap Lac) (not_inside_of_left Lap Laz Lac) (not_inside_of_left Lar Lap Lac) (not_inside_of_left Lap Lar Lac)
        (not_inside_of_left Lcz Lcr Lcp) (not_inside_of_left Lcr Lcz Lcp) (not_inside_of_left Lcz Lcr Lca) (not_inside_of_left Lcr Lcz Lca)
        (not_inside_of_left Lcz Lcp Lca) (not_inside_of_left Lcp Lcz Lca) (not_inside_of_left Lcr Lcp Lca) (not_inside_of_left Lcp Lcr Lca) with h | h
    · exact ⟨z, by simp, r, by simp, a, by simp, c, by simp, p, by simp, h⟩
    · exact ⟨z, by simp, r, by simp, c, by simp, a, by simp, p, by simp, h⟩
  have Hrpad : (0 < det3 z r a ∧ det3 z p a < 0) →
      (0 < det3 z r d ∧ det3 z p d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z r p a d
        (by rw [show det3 z r p = -det3 p r z by unfold det3; ring]; exact neg_ne_zero.mpr N467) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047) (by rw [show det3 r p a = -det3 a p r by unfold det3; ring]; exact neg_ne_zero.mpr N046) (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367)
        (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347) (by rw [show det3 r p d = -det3 d p r by unfold det3; ring]; exact neg_ne_zero.mpr N346) (by rw [show det3 z a d = det3 a d z by unfold det3; ring]; exact N037) (by rw [show det3 r a d = det3 a d r by unfold det3; ring]; exact N036) (by rw [show det3 p a d = det3 a d p by unfold det3; ring]; exact N034)
        hrpz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_right Raz Rar Rap) (not_inside_of_right Rar Raz Rap) (not_inside_of_right Raz Rar Rad) (not_inside_of_right Rar Raz Rad)
        (not_inside_of_right Raz Rap Rad) (not_inside_of_right Rap Raz Rad) (not_inside_of_right Rar Rap Rad) (not_inside_of_right Rap Rar Rad)
        (not_inside_of_left Ldz Ldr Ldp) (not_inside_of_left Ldr Ldz Ldp) (not_inside_of_left Ldz Ldr Lda) (not_inside_of_left Ldr Ldz Lda)
        (not_inside_of_left Ldz Ldp Lda) (not_inside_of_left Ldp Ldz Lda) (not_inside_of_left Ldr Ldp Lda) (not_inside_of_left Ldp Ldr Lda) with h | h
    · exact ⟨z, by simp, r, by simp, a, by simp, d, by simp, p, by simp, h⟩
    · exact ⟨z, by simp, r, by simp, d, by simp, a, by simp, p, by simp, h⟩
  have Hrpbc : (0 < det3 z r b ∧ det3 z p b < 0) →
      (0 < det3 z r c ∧ det3 z p c < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z r p b c
        (by rw [show det3 z r p = -det3 p r z by unfold det3; ring]; exact neg_ne_zero.mpr N467) (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167) (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147) (by rw [show det3 r p b = -det3 b p r by unfold det3; ring]; exact neg_ne_zero.mpr N146) (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267)
        (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247) (by rw [show det3 r p c = -det3 c p r by unfold det3; ring]; exact neg_ne_zero.mpr N246) (by rw [show det3 z b c = det3 b c z by unfold det3; ring]; exact N127) (by rw [show det3 r b c = det3 b c r by unfold det3; ring]; exact N126) (by rw [show det3 p b c = det3 b c p by unfold det3; ring]; exact N124)
        hrpz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lbz Lbr Lbp) (not_inside_of_left Lbr Lbz Lbp) (not_inside_of_left Lbz Lbr Lbc) (not_inside_of_left Lbr Lbz Lbc)
        (not_inside_of_left Lbz Lbp Lbc) (not_inside_of_left Lbp Lbz Lbc) (not_inside_of_left Lbr Lbp Lbc) (not_inside_of_left Lbp Lbr Lbc)
        (not_inside_of_right Rcz Rcr Rcp) (not_inside_of_right Rcr Rcz Rcp) (not_inside_of_right Rcz Rcr Rcb) (not_inside_of_right Rcr Rcz Rcb)
        (not_inside_of_right Rcz Rcp Rcb) (not_inside_of_right Rcp Rcz Rcb) (not_inside_of_right Rcr Rcp Rcb) (not_inside_of_right Rcp Rcr Rcb) with h | h
    · exact ⟨z, by simp, r, by simp, b, by simp, c, by simp, p, by simp, h⟩
    · exact ⟨z, by simp, r, by simp, c, by simp, b, by simp, p, by simp, h⟩
  have Hrpbd : (0 < det3 z r b ∧ det3 z p b < 0) →
      (0 < det3 z r d ∧ det3 z p d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z r p b d
        (by rw [show det3 z r p = -det3 p r z by unfold det3; ring]; exact neg_ne_zero.mpr N467) (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167) (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147) (by rw [show det3 r p b = -det3 b p r by unfold det3; ring]; exact neg_ne_zero.mpr N146) (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367)
        (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347) (by rw [show det3 r p d = -det3 d p r by unfold det3; ring]; exact neg_ne_zero.mpr N346) (by rw [show det3 z b d = det3 b d z by unfold det3; ring]; exact N137) (by rw [show det3 r b d = det3 b d r by unfold det3; ring]; exact N136) (by rw [show det3 p b d = det3 b d p by unfold det3; ring]; exact N134)
        hrpz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lbz Lbr Lbp) (not_inside_of_left Lbr Lbz Lbp) (not_inside_of_left Lbz Lbr Lbd) (not_inside_of_left Lbr Lbz Lbd)
        (not_inside_of_left Lbz Lbp Lbd) (not_inside_of_left Lbp Lbz Lbd) (not_inside_of_left Lbr Lbp Lbd) (not_inside_of_left Lbp Lbr Lbd)
        (not_inside_of_left Ldz Ldr Ldp) (not_inside_of_left Ldr Ldz Ldp) (not_inside_of_left Ldz Ldr Ldb) (not_inside_of_left Ldr Ldz Ldb)
        (not_inside_of_left Ldz Ldp Ldb) (not_inside_of_left Ldp Ldz Ldb) (not_inside_of_left Ldr Ldp Ldb) (not_inside_of_left Ldp Ldr Ldb) with h | h
    · exact ⟨z, by simp, r, by simp, b, by simp, d, by simp, p, by simp, h⟩
    · exact ⟨z, by simp, r, by simp, d, by simp, b, by simp, p, by simp, h⟩
  have Hrpcd : (0 < det3 z r c ∧ det3 z p c < 0) →
      (0 < det3 z r d ∧ det3 z p d < 0) →
      HasConv5 ({a, b, c, d, p, q, r, z} : Finset ℝ²) := by
    intro hx hy
    rcases wedge_pent z r p c d
        (by rw [show det3 z r p = -det3 p r z by unfold det3; ring]; exact neg_ne_zero.mpr N467) (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267) (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247) (by rw [show det3 r p c = -det3 c p r by unfold det3; ring]; exact neg_ne_zero.mpr N246) (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367)
        (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347) (by rw [show det3 r p d = -det3 d p r by unfold det3; ring]; exact neg_ne_zero.mpr N346) (by rw [show det3 z c d = det3 c d z by unfold det3; ring]; exact N237) (by rw [show det3 r c d = det3 c d r by unfold det3; ring]; exact N236) (by rw [show det3 p c d = det3 c d p by unfold det3; ring]; exact N234)
        hrpz hx.1 hx.2 hy.1 hy.2
        (not_inside_of_left Lcz Lcr Lcp) (not_inside_of_left Lcr Lcz Lcp) (not_inside_of_left Lcz Lcr Lcd) (not_inside_of_left Lcr Lcz Lcd)
        (not_inside_of_left Lcz Lcp Lcd) (not_inside_of_left Lcp Lcz Lcd) (not_inside_of_left Lcr Lcp Lcd) (not_inside_of_left Lcp Lcr Lcd)
        (not_inside_of_right Rdz Rdr Rdp) (not_inside_of_right Rdr Rdz Rdp) (not_inside_of_right Rdz Rdr Rdc) (not_inside_of_right Rdr Rdz Rdc)
        (not_inside_of_right Rdz Rdp Rdc) (not_inside_of_right Rdp Rdz Rdc) (not_inside_of_right Rdr Rdp Rdc) (not_inside_of_right Rdp Rdr Rdc) with h | h
    · exact ⟨z, by simp, r, by simp, c, by simp, d, by simp, p, by simp, h⟩
    · exact ⟨z, by simp, r, by simp, d, by simp, c, by simp, p, by simp, h⟩
  have wa := wedge_tri z p q r a
    (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p r = det3 p r z by unfold det3; ring]; exact N467) (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) N456 (by rw [show det3 z p a = -det3 a p z by unfold det3; ring]; exact neg_ne_zero.mpr N047)
    (by rw [show det3 z q a = -det3 a q z by unfold det3; ring]; exact neg_ne_zero.mpr N057) (by rw [show det3 p q a = det3 a p q by unfold det3; ring]; exact N045) (by rw [show det3 z r a = -det3 a r z by unfold det3; ring]; exact neg_ne_zero.mpr N067) (by rw [show det3 p r a = det3 a p r by unfold det3; ring]; exact N046) (by rw [show det3 q r a = det3 a q r by unfold det3; ring]; exact N056)
    hpqz hqrz hrpz
  have wb := wedge_tri z p q r b
    (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p r = det3 p r z by unfold det3; ring]; exact N467) (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) N456 (by rw [show det3 z p b = -det3 b p z by unfold det3; ring]; exact neg_ne_zero.mpr N147)
    (by rw [show det3 z q b = -det3 b q z by unfold det3; ring]; exact neg_ne_zero.mpr N157) (by rw [show det3 p q b = det3 b p q by unfold det3; ring]; exact N145) (by rw [show det3 z r b = -det3 b r z by unfold det3; ring]; exact neg_ne_zero.mpr N167) (by rw [show det3 p r b = det3 b p r by unfold det3; ring]; exact N146) (by rw [show det3 q r b = det3 b q r by unfold det3; ring]; exact N156)
    hpqz hqrz hrpz
  have wc := wedge_tri z p q r c
    (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p r = det3 p r z by unfold det3; ring]; exact N467) (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) N456 (by rw [show det3 z p c = -det3 c p z by unfold det3; ring]; exact neg_ne_zero.mpr N247)
    (by rw [show det3 z q c = -det3 c q z by unfold det3; ring]; exact neg_ne_zero.mpr N257) (by rw [show det3 p q c = det3 c p q by unfold det3; ring]; exact N245) (by rw [show det3 z r c = -det3 c r z by unfold det3; ring]; exact neg_ne_zero.mpr N267) (by rw [show det3 p r c = det3 c p r by unfold det3; ring]; exact N246) (by rw [show det3 q r c = det3 c q r by unfold det3; ring]; exact N256)
    hpqz hqrz hrpz
  have wd := wedge_tri z p q r d
    (by rw [show det3 z p q = det3 p q z by unfold det3; ring]; exact N457) (by rw [show det3 z p r = det3 p r z by unfold det3; ring]; exact N467) (by rw [show det3 z q r = det3 q r z by unfold det3; ring]; exact N567) N456 (by rw [show det3 z p d = -det3 d p z by unfold det3; ring]; exact neg_ne_zero.mpr N347)
    (by rw [show det3 z q d = -det3 d q z by unfold det3; ring]; exact neg_ne_zero.mpr N357) (by rw [show det3 p q d = det3 d p q by unfold det3; ring]; exact N345) (by rw [show det3 z r d = -det3 d r z by unfold det3; ring]; exact neg_ne_zero.mpr N367) (by rw [show det3 p r d = det3 d p r by unfold det3; ring]; exact N346) (by rw [show det3 q r d = det3 d q r by unfold det3; ring]; exact N356)
    hpqz hqrz hrpz
  rcases wa with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · rcases wb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hpqab ⟨a1, a2⟩ ⟨b1, b2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hpqac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hpqac ⟨a1, a2⟩ ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hqrbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hqrbc ⟨b1, b2⟩ ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hqrbd ⟨b1, b2⟩ ⟨d1, d2⟩
        · exact Hrpcd ⟨c1, c2⟩ ⟨d1, d2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hpqac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hpqac ⟨a1, a2⟩ ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hqrcd ⟨c1, c2⟩ ⟨d1, d2⟩
        · exact Hrpbd ⟨b1, b2⟩ ⟨d1, d2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hrpbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hrpbc ⟨b1, b2⟩ ⟨c1, c2⟩
  · rcases wb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hqrad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hpqbc ⟨b1, b2⟩ ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hqrac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hqrac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hqrac ⟨a1, a2⟩ ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqbd ⟨b1, b2⟩ ⟨d1, d2⟩
        · exact Hqrad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hrpcd ⟨c1, c2⟩ ⟨d1, d2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hqrab ⟨a1, a2⟩ ⟨b1, b2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqcd ⟨c1, c2⟩ ⟨d1, d2⟩
        · exact Hqrad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hrpbd ⟨b1, b2⟩ ⟨d1, d2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hqrac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hqrac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hqrac ⟨a1, a2⟩ ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hrpbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hqrad ⟨a1, a2⟩ ⟨d1, d2⟩
        · exact Hrpbc ⟨b1, b2⟩ ⟨c1, c2⟩
  · rcases wb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hpqbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hrpad ⟨a1, a2⟩ ⟨d1, d2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqbd ⟨b1, b2⟩ ⟨d1, d2⟩
        · exact Hqrcd ⟨c1, c2⟩ ⟨d1, d2⟩
        · exact Hrpad ⟨a1, a2⟩ ⟨d1, d2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hrpac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hrpac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hrpac ⟨a1, a2⟩ ⟨c1, c2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hpqcd ⟨c1, c2⟩ ⟨d1, d2⟩
        · exact Hqrbd ⟨b1, b2⟩ ⟨d1, d2⟩
        · exact Hrpad ⟨a1, a2⟩ ⟨d1, d2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hqrbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hqrbc ⟨b1, b2⟩ ⟨c1, c2⟩
        · exact Hrpad ⟨a1, a2⟩ ⟨d1, d2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hrpac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hrpac ⟨a1, a2⟩ ⟨c1, c2⟩
        · exact Hrpac ⟨a1, a2⟩ ⟨c1, c2⟩
    · rcases wc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
      · rcases wd with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩
        · exact Hrpab ⟨a1, a2⟩ ⟨b1, b2⟩

end Erdos216.G5
