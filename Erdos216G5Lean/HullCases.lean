/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Oracle5

/-!
# W3: convex-hull trichotomy for `conv5_of_ten`

A finite set of at least three points in general position has a convex pentagon, or its hull is
a triangle (all other points strictly inside), or its hull is a quadrilateral.  Proved by adding
one point at a time; each step is a five-point oracle fact.
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

set_option maxHeartbeats 4000000 in
theorem hullT1y_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b4 && b6 && !b5 && !b1 && b3 && !b2) = true → ((b7 && !b8)) = true := by
  decide +kernel

theorem hullT1y (a b c x y : ℝ²)
    (n012 : det3 a b c ≠ 0) (n013 : det3 a b x ≠ 0) (n023 : det3 a c x ≠ 0) (n123 : det3 b c x ≠ 0) (n014 : det3 a b y ≠ 0)
    (n024 : det3 a c y ≠ 0) (n124 : det3 b c y ≠ 0) (n034 : det3 a x y ≠ 0) (n134 : det3 b x y ≠ 0) (n234 : det3 c x y ≠ 0)
    (h0 : 0 < det3 a b c)
    (h1 : 0 < det3 a b y)
    (h2 : 0 < det3 b c y)
    (h3 : 0 < det3 c a y)
    (h4 : det3 a b x < 0)
    (h5 : 0 < det3 b c x)
    (h6 : 0 < det3 c a x)
    : (0 < det3 a x y ∧ 0 < det3 x b y) := by
  have hGP := gp5_explicit a b c x y n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullT1y_check _ _ _ _ _ _ _ _ _ _ hGP
  have q203 : det3 c a x = -det3 a c x := by unfold det3; ring
  have q204 : det3 c a y = -det3 a c y := by unfold det3; ring
  have q314 : det3 x b y = -det3 b x y := by unfold det3; ring
  have f0 : decide (0 < det3 a b c) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a b y) = true := decide_eq_true h1
  have f2 : decide (0 < det3 b c y) = true := decide_eq_true h2
  have f3 : decide (0 < det3 a c y) = false := decide_eq_false (fun hc => by linarith only [h3, q204, hc])
  have f4 : decide (0 < det3 a b x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 b c x) = true := decide_eq_true h5
  have f6 : decide (0 < det3 a c x) = false := decide_eq_false (fun hc => by linarith only [h6, q203, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨c0_0, c0_1⟩ := hC
  exact ⟨of_decide_eq_true c0_0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n134, q314])⟩

set_option maxHeartbeats 4000000 in
theorem hullT2y_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b4 && b6 && !b5 && !b1 && !b3 && !b2) = true → ((b7 && !b9)) = true := by
  decide +kernel

theorem hullT2y (a b c x y : ℝ²)
    (n012 : det3 a b c ≠ 0) (n013 : det3 a b x ≠ 0) (n023 : det3 a c x ≠ 0) (n123 : det3 b c x ≠ 0) (n014 : det3 a b y ≠ 0)
    (n024 : det3 a c y ≠ 0) (n124 : det3 b c y ≠ 0) (n034 : det3 a x y ≠ 0) (n134 : det3 b x y ≠ 0) (n234 : det3 c x y ≠ 0)
    (h0 : 0 < det3 a b c)
    (h1 : 0 < det3 a b y)
    (h2 : 0 < det3 b c y)
    (h3 : 0 < det3 c a y)
    (h4 : det3 a b x < 0)
    (h5 : det3 b c x < 0)
    (h6 : 0 < det3 c a x)
    : (0 < det3 a x y ∧ 0 < det3 x c y) := by
  have hGP := gp5_explicit a b c x y n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullT2y_check _ _ _ _ _ _ _ _ _ _ hGP
  have q203 : det3 c a x = -det3 a c x := by unfold det3; ring
  have q204 : det3 c a y = -det3 a c y := by unfold det3; ring
  have q324 : det3 x c y = -det3 c x y := by unfold det3; ring
  have f0 : decide (0 < det3 a b c) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a b y) = true := decide_eq_true h1
  have f2 : decide (0 < det3 b c y) = true := decide_eq_true h2
  have f3 : decide (0 < det3 a c y) = false := decide_eq_false (fun hc => by linarith only [h3, q204, hc])
  have f4 : decide (0 < det3 a b x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 b c x) = false := decide_eq_false (not_lt.mpr h5.le)
  have f6 : decide (0 < det3 a c x) = false := decide_eq_false (fun hc => by linarith only [h6, q203, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨c0_0, c0_1⟩ := hC
  exact ⟨of_decide_eq_true c0_0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n234, q324])⟩

set_option maxHeartbeats 4000000 in
theorem hullQ1_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b1 && b2 && b3 && !b4 && b6 && b9 && !b7) = true → ((!b4 && !b5 && !b7 && b0 && b1 && b2 && b6 && b8 && b9 && b3)) = true := by
  decide +kernel

theorem hullQ1 (a b c d x : ℝ²)
    (n012 : det3 a b c ≠ 0) (n013 : det3 a b d ≠ 0) (n023 : det3 a c d ≠ 0) (n123 : det3 b c d ≠ 0) (n014 : det3 a b x ≠ 0)
    (n024 : det3 a c x ≠ 0) (n124 : det3 b c x ≠ 0) (n034 : det3 a d x ≠ 0) (n134 : det3 b d x ≠ 0) (n234 : det3 c d x ≠ 0)
    (h0 : 0 < det3 a b c)
    (h1 : 0 < det3 a b d)
    (h2 : 0 < det3 a c d)
    (h3 : 0 < det3 b c d)
    (h4 : det3 a b x < 0)
    (h5 : 0 < det3 b c x)
    (h6 : 0 < det3 c d x)
    (h7 : 0 < det3 d a x)
    : Conv5 a x b c d := by
  have hGP := gp5_explicit a b c d x n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ1_check _ _ _ _ _ _ _ _ _ _ hGP
  have q041 : det3 a x b = -det3 a b x := by unfold det3; ring
  have q042 : det3 a x c = -det3 a c x := by unfold det3; ring
  have q043 : det3 a x d = -det3 a d x := by unfold det3; ring
  have q304 : det3 d a x = -det3 a d x := by unfold det3; ring
  have q412 : det3 x b c = det3 b c x := by unfold det3; ring
  have q413 : det3 x b d = det3 b d x := by unfold det3; ring
  have q423 : det3 x c d = det3 c d x := by unfold det3; ring
  have f0 : decide (0 < det3 a b c) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a b d) = true := decide_eq_true h1
  have f2 : decide (0 < det3 a c d) = true := decide_eq_true h2
  have f3 : decide (0 < det3 b c d) = true := decide_eq_true h3
  have f4 : decide (0 < det3 a b x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 b c x) = true := decide_eq_true h5
  have f6 : decide (0 < det3 c d x) = true := decide_eq_true h6
  have f7 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h7, q304, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6, f7]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c0_0, c0_1⟩, c0_2⟩, c0_3⟩, c0_4⟩, c0_5⟩, c0_6⟩, c0_7⟩, c0_8⟩, c0_9⟩ := hC
  exact ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_0)) n014, q041]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n024, q042]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_2)) n034, q043]), of_decide_eq_true c0_3, of_decide_eq_true c0_4, of_decide_eq_true c0_5, (by linarith only [of_decide_eq_true c0_6, q412]), (by linarith only [of_decide_eq_true c0_7, q413]), (by linarith only [of_decide_eq_true c0_8, q423]), of_decide_eq_true c0_9⟩

set_option maxHeartbeats 4000000 in
theorem hullQ2_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b1 && b2 && b3 && !b4 && !b6 && b9 && !b7) = true → ((!b5 && !b7 && b9 && !b4 && !b6 && !b5)) = true := by
  decide +kernel

theorem hullQ2 (a b c d x : ℝ²)
    (n012 : det3 a b c ≠ 0) (n013 : det3 a b d ≠ 0) (n023 : det3 a c d ≠ 0) (n123 : det3 b c d ≠ 0) (n014 : det3 a b x ≠ 0)
    (n024 : det3 a c x ≠ 0) (n124 : det3 b c x ≠ 0) (n034 : det3 a d x ≠ 0) (n134 : det3 b d x ≠ 0) (n234 : det3 c d x ≠ 0)
    (h0 : 0 < det3 a b c)
    (h1 : 0 < det3 a b d)
    (h2 : 0 < det3 a c d)
    (h3 : 0 < det3 b c d)
    (h4 : det3 a b x < 0)
    (h5 : det3 b c x < 0)
    (h6 : 0 < det3 c d x)
    (h7 : 0 < det3 d a x)
    : (0 < det3 a x c ∧ 0 < det3 a x d ∧ 0 < det3 x c d ∧ 0 < det3 a x b ∧ 0 < det3 x c b ∧ det3 a c x < 0) := by
  have hGP := gp5_explicit a b c d x n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ2_check _ _ _ _ _ _ _ _ _ _ hGP
  have q041 : det3 a x b = -det3 a b x := by unfold det3; ring
  have q042 : det3 a x c = -det3 a c x := by unfold det3; ring
  have q043 : det3 a x d = -det3 a d x := by unfold det3; ring
  have q304 : det3 d a x = -det3 a d x := by unfold det3; ring
  have q421 : det3 x c b = -det3 b c x := by unfold det3; ring
  have q423 : det3 x c d = det3 c d x := by unfold det3; ring
  have f0 : decide (0 < det3 a b c) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a b d) = true := decide_eq_true h1
  have f2 : decide (0 < det3 a c d) = true := decide_eq_true h2
  have f3 : decide (0 < det3 b c d) = true := decide_eq_true h3
  have f4 : decide (0 < det3 a b x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 b c x) = false := decide_eq_false (not_lt.mpr h5.le)
  have f6 : decide (0 < det3 c d x) = true := decide_eq_true h6
  have f7 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h7, q304, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6, f7]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨⟨⟨⟨⟨c0_0, c0_1⟩, c0_2⟩, c0_3⟩, c0_4⟩, c0_5⟩ := hC
  exact ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_0)) n024, q042]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n034, q043]), (by linarith only [of_decide_eq_true c0_2, q423]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_3)) n014, q041]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_4)) n124, q421]), (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_5)) n024)⟩

set_option maxHeartbeats 4000000 in
theorem hullQ3_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b1 && b2 && b3 && !b4 && !b9 && b6 && !b7) = true → (false) = true := by
  decide +kernel

theorem hullQ3 (a b c d x : ℝ²)
    (n012 : det3 a b c ≠ 0) (n013 : det3 a b d ≠ 0) (n023 : det3 a c d ≠ 0) (n123 : det3 b c d ≠ 0) (n014 : det3 a b x ≠ 0)
    (n024 : det3 a c x ≠ 0) (n124 : det3 b c x ≠ 0) (n034 : det3 a d x ≠ 0) (n134 : det3 b d x ≠ 0) (n234 : det3 c d x ≠ 0)
    (h0 : 0 < det3 a b c)
    (h1 : 0 < det3 a b d)
    (h2 : 0 < det3 a c d)
    (h3 : 0 < det3 b c d)
    (h4 : det3 a b x < 0)
    (h5 : det3 c d x < 0)
    (h6 : 0 < det3 b c x)
    (h7 : 0 < det3 d a x)
    : False := by
  have hGP := gp5_explicit a b c d x n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ3_check _ _ _ _ _ _ _ _ _ _ hGP
  have q304 : det3 d a x = -det3 a d x := by unfold det3; ring
  have f0 : decide (0 < det3 a b c) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a b d) = true := decide_eq_true h1
  have f2 : decide (0 < det3 a c d) = true := decide_eq_true h2
  have f3 : decide (0 < det3 b c d) = true := decide_eq_true h3
  have f4 : decide (0 < det3 a b x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 c d x) = false := decide_eq_false (not_lt.mpr h5.le)
  have f6 : decide (0 < det3 b c x) = true := decide_eq_true h6
  have f7 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h7, q304, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6, f7]; rfl)
  exact absurd hC Bool.false_ne_true

set_option maxHeartbeats 4000000 in
theorem hullQ4_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b1 && b2 && b3 && !b4 && !b6 && !b9 && !b7) = true → ((!b4 && !b8 && !b5 && !b9 && !b5)) = true := by
  decide +kernel

theorem hullQ4 (a b c d x : ℝ²)
    (n012 : det3 a b c ≠ 0) (n013 : det3 a b d ≠ 0) (n023 : det3 a c d ≠ 0) (n123 : det3 b c d ≠ 0) (n014 : det3 a b x ≠ 0)
    (n024 : det3 a c x ≠ 0) (n124 : det3 b c x ≠ 0) (n034 : det3 a d x ≠ 0) (n134 : det3 b d x ≠ 0) (n234 : det3 c d x ≠ 0)
    (h0 : 0 < det3 a b c)
    (h1 : 0 < det3 a b d)
    (h2 : 0 < det3 a c d)
    (h3 : 0 < det3 b c d)
    (h4 : det3 a b x < 0)
    (h5 : det3 b c x < 0)
    (h6 : det3 c d x < 0)
    (h7 : 0 < det3 d a x)
    : (0 < det3 a x b ∧ 0 < det3 x d b ∧ 0 < det3 a x c ∧ 0 < det3 x d c ∧ det3 a c x < 0) := by
  have hGP := gp5_explicit a b c d x n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ4_check _ _ _ _ _ _ _ _ _ _ hGP
  have q041 : det3 a x b = -det3 a b x := by unfold det3; ring
  have q042 : det3 a x c = -det3 a c x := by unfold det3; ring
  have q304 : det3 d a x = -det3 a d x := by unfold det3; ring
  have q431 : det3 x d b = -det3 b d x := by unfold det3; ring
  have q432 : det3 x d c = -det3 c d x := by unfold det3; ring
  have f0 : decide (0 < det3 a b c) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a b d) = true := decide_eq_true h1
  have f2 : decide (0 < det3 a c d) = true := decide_eq_true h2
  have f3 : decide (0 < det3 b c d) = true := decide_eq_true h3
  have f4 : decide (0 < det3 a b x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 b c x) = false := decide_eq_false (not_lt.mpr h5.le)
  have f6 : decide (0 < det3 c d x) = false := decide_eq_false (not_lt.mpr h6.le)
  have f7 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h7, q304, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6, f7]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨⟨⟨⟨c0_0, c0_1⟩, c0_2⟩, c0_3⟩, c0_4⟩ := hC
  exact ⟨(by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_0)) n014, q041]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n134, q431]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_2)) n024, q042]), (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_3)) n234, q432]), (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_4)) n024)⟩

set_option maxHeartbeats 4000000 in
theorem hullQ2y_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b4 && b6 && !b5 && b3 && !b2 && !b1) = true → ((b7 && !b8)) = true := by
  decide +kernel

theorem hullQ2y (a c d x y : ℝ²)
    (n012 : det3 a c d ≠ 0) (n013 : det3 a c x ≠ 0) (n023 : det3 a d x ≠ 0) (n123 : det3 c d x ≠ 0) (n014 : det3 a c y ≠ 0)
    (n024 : det3 a d y ≠ 0) (n124 : det3 c d y ≠ 0) (n034 : det3 a x y ≠ 0) (n134 : det3 c x y ≠ 0) (n234 : det3 d x y ≠ 0)
    (h0 : 0 < det3 a c d)
    (h1 : 0 < det3 a c y)
    (h2 : 0 < det3 c d y)
    (h3 : 0 < det3 d a y)
    (h4 : 0 < det3 c d x)
    (h5 : 0 < det3 d a x)
    (h6 : det3 a c x < 0)
    : (0 < det3 a x y ∧ 0 < det3 x c y) := by
  have hGP := gp5_explicit a c d x y n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ2y_check _ _ _ _ _ _ _ _ _ _ hGP
  have q203 : det3 d a x = -det3 a d x := by unfold det3; ring
  have q204 : det3 d a y = -det3 a d y := by unfold det3; ring
  have q314 : det3 x c y = -det3 c x y := by unfold det3; ring
  have f0 : decide (0 < det3 a c d) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a c y) = true := decide_eq_true h1
  have f2 : decide (0 < det3 c d y) = true := decide_eq_true h2
  have f3 : decide (0 < det3 a d y) = false := decide_eq_false (fun hc => by linarith only [h3, q204, hc])
  have f4 : decide (0 < det3 c d x) = true := decide_eq_true h4
  have f5 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h5, q203, hc])
  have f6 : decide (0 < det3 a c x) = false := decide_eq_false (not_lt.mpr h6.le)
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨c0_0, c0_1⟩ := hC
  exact ⟨of_decide_eq_true c0_0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n134, q314])⟩

set_option maxHeartbeats 4000000 in
theorem hullQ4y_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b4 && b6 && !b5 && !b3 && !b2 && !b1) = true → ((b7 && !b9)) = true := by
  decide +kernel

theorem hullQ4y (a c d x y : ℝ²)
    (n012 : det3 a c d ≠ 0) (n013 : det3 a c x ≠ 0) (n023 : det3 a d x ≠ 0) (n123 : det3 c d x ≠ 0) (n014 : det3 a c y ≠ 0)
    (n024 : det3 a d y ≠ 0) (n124 : det3 c d y ≠ 0) (n034 : det3 a x y ≠ 0) (n134 : det3 c x y ≠ 0) (n234 : det3 d x y ≠ 0)
    (h0 : 0 < det3 a c d)
    (h1 : 0 < det3 a c y)
    (h2 : 0 < det3 c d y)
    (h3 : 0 < det3 d a y)
    (h4 : det3 c d x < 0)
    (h5 : 0 < det3 d a x)
    (h6 : det3 a c x < 0)
    : (0 < det3 a x y ∧ 0 < det3 x d y) := by
  have hGP := gp5_explicit a c d x y n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ4y_check _ _ _ _ _ _ _ _ _ _ hGP
  have q203 : det3 d a x = -det3 a d x := by unfold det3; ring
  have q204 : det3 d a y = -det3 a d y := by unfold det3; ring
  have q324 : det3 x d y = -det3 d x y := by unfold det3; ring
  have f0 : decide (0 < det3 a c d) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a c y) = true := decide_eq_true h1
  have f2 : decide (0 < det3 c d y) = true := decide_eq_true h2
  have f3 : decide (0 < det3 a d y) = false := decide_eq_false (fun hc => by linarith only [h3, q204, hc])
  have f4 : decide (0 < det3 c d x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h5, q203, hc])
  have f6 : decide (0 < det3 a c x) = false := decide_eq_false (not_lt.mpr h6.le)
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨c0_0, c0_1⟩ := hC
  exact ⟨of_decide_eq_true c0_0, (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_1)) n234, q324])⟩

set_option maxHeartbeats 4000000 in
theorem hullQ4y2_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b0 && b7 && !b8 && !b4 && !b3 && !b2 && !b1 && b6 && !b5) = true → ((!b9)) = true := by
  decide +kernel

theorem hullQ4y2 (a c d x y : ℝ²)
    (n012 : det3 a c d ≠ 0) (n013 : det3 a c x ≠ 0) (n023 : det3 a d x ≠ 0) (n123 : det3 c d x ≠ 0) (n014 : det3 a c y ≠ 0)
    (n024 : det3 a d y ≠ 0) (n124 : det3 c d y ≠ 0) (n034 : det3 a x y ≠ 0) (n134 : det3 c x y ≠ 0) (n234 : det3 d x y ≠ 0)
    (h0 : 0 < det3 a c d)
    (h1 : 0 < det3 a x y)
    (h2 : 0 < det3 x c y)
    (h3 : 0 < det3 c a y)
    (h4 : det3 c d x < 0)
    (h5 : 0 < det3 d a x)
    (h6 : det3 a c x < 0)
    (h7 : 0 < det3 c d y)
    (h8 : 0 < det3 d a y)
    : (0 < det3 x d y) := by
  have hGP := gp5_explicit a c d x y n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := hullQ4y2_check _ _ _ _ _ _ _ _ _ _ hGP
  have q104 : det3 c a y = -det3 a c y := by unfold det3; ring
  have q203 : det3 d a x = -det3 a d x := by unfold det3; ring
  have q204 : det3 d a y = -det3 a d y := by unfold det3; ring
  have q314 : det3 x c y = -det3 c x y := by unfold det3; ring
  have q324 : det3 x d y = -det3 d x y := by unfold det3; ring
  have f0 : decide (0 < det3 a c d) = true := decide_eq_true h0
  have f1 : decide (0 < det3 a x y) = true := decide_eq_true h1
  have f2 : decide (0 < det3 c x y) = false := decide_eq_false (fun hc => by linarith only [h2, q314, hc])
  have f3 : decide (0 < det3 a c y) = false := decide_eq_false (fun hc => by linarith only [h3, q104, hc])
  have f4 : decide (0 < det3 c d x) = false := decide_eq_false (not_lt.mpr h4.le)
  have f5 : decide (0 < det3 a d x) = false := decide_eq_false (fun hc => by linarith only [h5, q203, hc])
  have f6 : decide (0 < det3 a c x) = false := decide_eq_false (not_lt.mpr h6.le)
  have f7 : decide (0 < det3 c d y) = true := decide_eq_true h7
  have f8 : decide (0 < det3 a d y) = false := decide_eq_false (fun hc => by linarith only [h8, q204, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6, f7, f8]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  exact (by linarith only [lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hC)) n234, q324])

/-- Four-term identity for a quadrilateral. -/
lemma det3_add4 (a b c d x : ℝ²) :
    det3 a b x + det3 b c x + det3 c d x + det3 d a x = det3 a b c + det3 a c d := by
  unfold det3; ring

/- ### Hull predicates -/

def Inside3 (a b c x : ℝ²) : Prop := 0 < det3 a b x ∧ 0 < det3 b c x ∧ 0 < det3 c a x
def Conv4 (a b c d : ℝ²) : Prop :=
  0 < det3 a b c ∧ 0 < det3 a b d ∧ 0 < det3 a c d ∧ 0 < det3 b c d
def Inside4 (a b c d x : ℝ²) : Prop :=
  0 < det3 a b x ∧ 0 < det3 b c x ∧ 0 < det3 c d x ∧ 0 < det3 d a x
def GenPos (S : Finset ℝ²) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → det3 x y z ≠ 0
def HullTri (S : Finset ℝ²) (a b c : ℝ²) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ 0 < det3 a b c ∧ ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → Inside3 a b c x
def HullQuad (S : Finset ℝ²) (a b c d : ℝ²) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ Conv4 a b c d ∧
    ∀ x ∈ S, x ≠ a → x ≠ b → x ≠ c → x ≠ d → Inside4 a b c d x
def HasConv5 (S : Finset ℝ²) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, Conv5 a b c d e

lemma GenPos.mono {S T : Finset ℝ²} (h : S ⊆ T) (hT : GenPos T) : GenPos S :=
  fun x hx y hy z hz => hT x (h hx) y (h hy) z (h hz)

lemma HasConv5.mono {S T : Finset ℝ²} (h : S ⊆ T) (hS : HasConv5 S) : HasConv5 T := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, hconv⟩ := hS
  exact ⟨a, h ha, b, h hb, c, h hc, d, h hd, e, h he, hconv⟩

lemma ne12_of_det3 {a b c : ℝ²} (h : det3 a b c ≠ 0) : a ≠ b := by
  rintro rfl; simp at h
lemma ne13_of_det3 {a b c : ℝ²} (h : det3 a b c ≠ 0) : a ≠ c := by
  rintro rfl; simp at h
lemma ne23_of_det3 {a b c : ℝ²} (h : det3 a b c ≠ 0) : b ≠ c := by
  rintro rfl; simp at h

lemma HullTri.rot {S : Finset ℝ²} {a b c : ℝ²} (h : HullTri S a b c) : HullTri S b c a := by
  obtain ⟨ha, hb, hc, hconv, hin⟩ := h
  refine ⟨hb, hc, ha, by rw [det3_cyc]; exact hconv, ?_⟩
  intro x hx hxb hxc hxa
  obtain ⟨h1, h2, h3⟩ := hin x hx hxa hxb hxc
  exact ⟨h2, h3, h1⟩

lemma Conv4.rot {a b c d : ℝ²} (h : Conv4 a b c d) : Conv4 b c d a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h4, ?_, ?_, ?_⟩
  · rw [det3_cyc]; exact h1
  · rw [det3_cyc]; exact h2
  · rw [det3_cyc]; exact h3

lemma HullQuad.rot {S : Finset ℝ²} {a b c d : ℝ²} (h : HullQuad S a b c d) : HullQuad S b c d a := by
  obtain ⟨ha, hb, hc, hd, hconv, hin⟩ := h
  refine ⟨hb, hc, hd, ha, hconv.rot, ?_⟩
  intro x hx hxb hxc hxd hxa
  obtain ⟨h1, h2, h3, h4⟩ := hin x hx hxa hxb hxc hxd
  exact ⟨h2, h3, h4, h1⟩

/- ### Adding a point to a hull triangle -/

/-- `x` beyond the edge `a b` only: the hull becomes the quadrilateral `a x b c`. -/
theorem step_tri1 (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S)) {a b c : ℝ²}
    (h : HullTri S a b c) (s1 : det3 a b x < 0) (s2 : 0 < det3 b c x) (s3 : 0 < det3 c a x) :
    HullQuad (insert x S) a x b c := by
  obtain ⟨ha, hb, hc, hconv, hin⟩ := h
  have nabc := hGP a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) c
    (Finset.mem_insert_of_mem hc)
  have hab : a ≠ b := ne12_of_det3 hconv.ne'
  have hac : a ≠ c := ne13_of_det3 hconv.ne'
  have hbc : b ≠ c := ne23_of_det3 hconv.ne'
  have hxa : x ≠ a := fun e => hx (e ▸ ha)
  have hxb : x ≠ b := fun e => hx (e ▸ hb)
  have hxc : x ≠ c := fun e => hx (e ▸ hc)
  refine ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self x S, Finset.mem_insert_of_mem hb,
    Finset.mem_insert_of_mem hc, ⟨?_, ?_, hconv, ?_⟩, ?_⟩
  · rw [det3_swap23]; linarith only [s1]
  · rw [show det3 a x c = det3 c a x by unfold det3; ring]; exact s3
  · rw [show det3 x b c = det3 b c x by unfold det3; ring]; exact s2
  intro y hy hya hyx hyb hyc
  have hyS : y ∈ S := by
    rcases Finset.mem_insert.mp hy with e | e
    · exact absurd e hyx
    · exact e
  obtain ⟨i1, i2, i3⟩ := hin y hyS hya hyb hyc
  have G : ∀ u v w, u ∈ insert x S → v ∈ insert x S → w ∈ insert x S → u ≠ v → v ≠ w → u ≠ w →
      det3 u v w ≠ 0 := fun u v w hu hv hw => hGP u hu v hv w hw
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have my := Finset.mem_insert_of_mem (b := x) hyS
  have := hullT1y a b c x y (G a b c ma mb mc hab hbc hac) (G a b x ma mb mx hab hxb.symm hxa.symm)
    (G a c x ma mc mx hac hxc.symm hxa.symm) (G b c x mb mc mx hbc hxc.symm hxb.symm)
    (G a b y ma mb my hab hyb.symm hya.symm) (G a c y ma mc my hac hyc.symm hya.symm)
    (G b c y mb mc my hbc hyc.symm hyb.symm) (G a x y ma mx my hxa.symm hyx.symm hya.symm)
    (G b x y mb mx my hxb.symm hyx.symm hyb.symm) (G c x y mc mx my hxc.symm hyx.symm hyc.symm)
    hconv i1 i2 i3 s1 s2 s3
  exact ⟨this.1, this.2, i2, i3⟩

/-- `x` beyond the edges `a b` and `b c`: the hull becomes the triangle `a x c`. -/
theorem step_tri2 (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S)) {a b c : ℝ²}
    (h : HullTri S a b c) (s1 : det3 a b x < 0) (s2 : det3 b c x < 0) (s3 : 0 < det3 c a x) :
    HullTri (insert x S) a x c := by
  obtain ⟨ha, hb, hc, hconv, hin⟩ := h
  have hab : a ≠ b := ne12_of_det3 hconv.ne'
  have hac : a ≠ c := ne13_of_det3 hconv.ne'
  have hbc : b ≠ c := ne23_of_det3 hconv.ne'
  have hxa : x ≠ a := fun e => hx (e ▸ ha)
  have hxb : x ≠ b := fun e => hx (e ▸ hb)
  have hxc : x ≠ c := fun e => hx (e ▸ hc)
  refine ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self x S, Finset.mem_insert_of_mem hc,
    by rw [show det3 a x c = det3 c a x by unfold det3; ring]; exact s3, ?_⟩
  intro y hy hya hyx hyc
  have G : ∀ u v w, u ∈ insert x S → v ∈ insert x S → w ∈ insert x S → u ≠ v → v ≠ w → u ≠ w →
      det3 u v w ≠ 0 := fun u v w hu hv hw => hGP u hu v hv w hw
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  rcases Finset.mem_insert.mp hy with e | hyS
  · exact absurd e hyx
  by_cases hyb : y = b
  · subst hyb
    refine ⟨by rw [det3_swap23]; linarith only [s1], ?_,
      by rw [show det3 c a y = det3 a y c by unfold det3; ring]; exact hconv⟩
    rw [show det3 x c y = -det3 y c x by unfold det3; ring]; linarith only [s2]
  obtain ⟨i1, i2, i3⟩ := hin y hyS hya hyb hyc
  have my := Finset.mem_insert_of_mem (b := x) hyS
  have := hullT2y a b c x y (G a b c ma mb mc hab hbc hac) (G a b x ma mb mx hab hxb.symm hxa.symm)
    (G a c x ma mc mx hac hxc.symm hxa.symm) (G b c x mb mc mx hbc hxc.symm hxb.symm)
    (G a b y ma mb my hab (Ne.symm hyb) hya.symm) (G a c y ma mc my hac hyc.symm hya.symm)
    (G b c y mb mc my hbc hyc.symm (Ne.symm hyb)) (G a x y ma mx my hxa.symm hyx.symm hya.symm)
    (G b x y mb mx my hxb.symm hyx.symm (Ne.symm hyb)) (G c x y mc mx my hxc.symm hyx.symm hyc.symm)
    hconv i1 i2 i3 s1 s2 s3
  exact ⟨this.1, this.2, i3⟩

theorem step_tri (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S)) {a b c : ℝ²}
    (h : HullTri S a b c) :
    HasConv5 (insert x S) ∨ (∃ a b c, HullTri (insert x S) a b c) ∨
      (∃ a b c d, HullQuad (insert x S) a b c d) := by
  have h' := h
  obtain ⟨ha, hb, hc, hconv, hin⟩ := h'
  have hab : a ≠ b := ne12_of_det3 hconv.ne'
  have hac : a ≠ c := ne13_of_det3 hconv.ne'
  have hbc : b ≠ c := ne23_of_det3 hconv.ne'
  have hxa : x ≠ a := fun e => hx (e ▸ ha)
  have hxb : x ≠ b := fun e => hx (e ▸ hb)
  have hxc : x ≠ c := fun e => hx (e ▸ hc)
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have n1 : det3 a b x ≠ 0 := hGP a ma b mb x mx hab hxb.symm hxa.symm
  have n2 : det3 b c x ≠ 0 := hGP b mb c mc x mx hbc hxc.symm hxb.symm
  have n3 : det3 c a x ≠ 0 := hGP c mc a ma x mx hac.symm hxa.symm hxc.symm
  have hsum := det3_add a b c x
  rcases lt_or_gt_of_ne n1 with s1 | s1 <;> rcases lt_or_gt_of_ne n2 with s2 | s2 <;>
    rcases lt_or_gt_of_ne n3 with s3 | s3
  · exfalso; linarith only [hsum, hconv, s1, s2, s3]
  · exact Or.inr (Or.inl ⟨a, x, c, step_tri2 S x hx hGP h s1 s2 s3⟩)
  · exact Or.inr (Or.inl ⟨c, x, b, step_tri2 S x hx hGP h.rot.rot s3 s1 s2⟩)
  · exact Or.inr (Or.inr ⟨a, x, b, c, step_tri1 S x hx hGP h s1 s2 s3⟩)
  · exact Or.inr (Or.inl ⟨b, x, a, step_tri2 S x hx hGP h.rot s2 s3 s1⟩)
  · exact Or.inr (Or.inr ⟨b, x, c, a, step_tri1 S x hx hGP h.rot s2 s3 s1⟩)
  · exact Or.inr (Or.inr ⟨c, x, a, b, step_tri1 S x hx hGP h.rot.rot s3 s1 s2⟩)
  · refine Or.inr (Or.inl ⟨a, b, c, ma, mb, mc, hconv, ?_⟩)
    intro y hy hya hyb hyc
    rcases Finset.mem_insert.mp hy with e | hyS
    · subst e; exact ⟨s1, s2, s3⟩
    · exact hin y hyS hya hyb hyc

/- ### Adding a point to a hull quadrilateral -/

/-- `x` beyond the edge `a b` only: `a x b c d` is a convex pentagon. -/
theorem step_quad1 (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S))
    {a b c d : ℝ²} (h : HullQuad S a b c d) (s1 : det3 a b x < 0) (s2 : 0 < det3 b c x)
    (s3 : 0 < det3 c d x) (s4 : 0 < det3 d a x) : HasConv5 (insert x S) := by
  obtain ⟨ha, hb, hc, hd, hconv, hin⟩ := h
  have eab : a ≠ b := ne12_of_det3 hconv.1.ne'
  have eac : a ≠ c := ne13_of_det3 hconv.1.ne'
  have ebc : b ≠ c := ne23_of_det3 hconv.1.ne'
  have ead : a ≠ d := ne13_of_det3 hconv.2.1.ne'
  have ebd : b ≠ d := ne23_of_det3 hconv.2.1.ne'
  have ecd : c ≠ d := ne23_of_det3 hconv.2.2.1.ne'
  have exa : x ≠ a := fun e => hx (e ▸ ha)
  have exb : x ≠ b := fun e => hx (e ▸ hb)
  have exc : x ≠ c := fun e => hx (e ▸ hc)
  have exd : x ≠ d := fun e => hx (e ▸ hd)
  have eba := eab.symm; have eca := eac.symm; have ecb := ebc.symm; have eda := ead.symm
  have edb := ebd.symm; have edc := ecd.symm; have eax := exa.symm; have ebx := exb.symm
  have ecx := exc.symm; have edx := exd.symm
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have md := Finset.mem_insert_of_mem (b := x) hd
  exact ⟨a, ma, x, mx, b, mb, c, mc, d, md, hullQ1 a b c d x
    (hGP a ma b mb c mc eab ebc eac) (hGP a ma b mb d md eab ebd ead) (hGP a ma c mc d md eac ecd ead) (hGP b mb c mc d md ebc ecd ebd) (hGP a ma b mb x mx eab ebx eax) (hGP a ma c mc x mx eac ecx eax) (hGP b mb c mc x mx ebc ecx ebx) (hGP a ma d md x mx ead edx eax) (hGP b mb d md x mx ebd edx ebx) (hGP c mc d md x mx ecd edx ecx)
    hconv.1 hconv.2.1 hconv.2.2.1 hconv.2.2.2 s1 s2 s3 s4⟩

/-- `x` beyond the edges `a b` and `b c`: the hull becomes the quadrilateral `a x c d`. -/
theorem step_quad2 (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S))
    {a b c d : ℝ²} (h : HullQuad S a b c d) (s1 : det3 a b x < 0) (s2 : det3 b c x < 0)
    (s3 : 0 < det3 c d x) (s4 : 0 < det3 d a x) : HullQuad (insert x S) a x c d := by
  obtain ⟨ha, hb, hc, hd, hconv, hin⟩ := h
  have eab : a ≠ b := ne12_of_det3 hconv.1.ne'
  have eac : a ≠ c := ne13_of_det3 hconv.1.ne'
  have ebc : b ≠ c := ne23_of_det3 hconv.1.ne'
  have ead : a ≠ d := ne13_of_det3 hconv.2.1.ne'
  have ebd : b ≠ d := ne23_of_det3 hconv.2.1.ne'
  have ecd : c ≠ d := ne23_of_det3 hconv.2.2.1.ne'
  have exa : x ≠ a := fun e => hx (e ▸ ha)
  have exb : x ≠ b := fun e => hx (e ▸ hb)
  have exc : x ≠ c := fun e => hx (e ▸ hc)
  have exd : x ≠ d := fun e => hx (e ▸ hd)
  have eba := eab.symm; have eca := eac.symm; have ecb := ebc.symm; have eda := ead.symm
  have edb := ebd.symm; have edc := ecd.symm; have eax := exa.symm; have ebx := exb.symm
  have ecx := exc.symm; have edx := exd.symm
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have md := Finset.mem_insert_of_mem (b := x) hd
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hullQ2 a b c d x
    (hGP a ma b mb c mc eab ebc eac) (hGP a ma b mb d md eab ebd ead) (hGP a ma c mc d md eac ecd ead) (hGP b mb c mc d md ebc ecd ebd) (hGP a ma b mb x mx eab ebx eax) (hGP a ma c mc x mx eac ecx eax) (hGP b mb c mc x mx ebc ecx ebx) (hGP a ma d md x mx ead edx eax) (hGP b mb d md x mx ebd edx ebx) (hGP c mc d md x mx ecd edx ecx)
    hconv.1 hconv.2.1 hconv.2.2.1 hconv.2.2.2 s1 s2 s3 s4
  refine ⟨ma, mx, mc, md, ⟨q1, q2, hconv.2.2.1, q3⟩, ?_⟩
  intro y hy hya hyx hyc hyd
  rcases Finset.mem_insert.mp hy with e | hyS
  · exact absurd e hyx
  by_cases hyb : y = b
  · subst hyb
    exact ⟨q4, q5, by rw [show det3 c d y = det3 y c d by unfold det3; ring]; exact hconv.2.2.2,
      by rw [show det3 d a y = det3 a y d by unfold det3; ring]; exact hconv.2.1⟩
  obtain ⟨i1, i2, i3, i4⟩ := hin y hyS hya hyb hyc hyd
  have my := Finset.mem_insert_of_mem (b := x) hyS
  have eay := hya.symm; have eby := Ne.symm hyb; have ecy := Ne.symm hyc; have edy := hyd.symm
  have exy := hyx.symm
  have eya := hya; have eyb := hyb; have eyc := hyc; have eyd := hyd; have eyx := hyx
  have nacy : det3 a c y ≠ 0 := hGP a ma c mc y my eac ecy eay
  have hcax : 0 < det3 c a x := by
    rw [show det3 c a x = -det3 a c x by unfold det3; ring]; linarith only [q6]
  rcases lt_or_gt_of_ne nacy with hacy | hacy
  · have hcay : 0 < det3 c a y := by
      rw [show det3 c a y = -det3 a c y by unfold det3; ring]; linarith only [hacy]
    have T := hullT2y a b c x y
      (hGP a ma b mb c mc eab ebc eac) (hGP a ma b mb x mx eab ebx eax) (hGP a ma c mc x mx eac ecx eax) (hGP b mb c mc x mx ebc ecx ebx) (hGP a ma b mb y my eab eby eay) (hGP a ma c mc y my eac ecy eay) (hGP b mb c mc y my ebc ecy eby) (hGP a ma x mx y my eax exy eay) (hGP b mb x mx y my ebx exy eby) (hGP c mc x mx y my ecx exy ecy)
      hconv.1 i1 i2 hcay s1 s2 hcax
    exact ⟨T.1, T.2, i3, i4⟩
  · have T := hullQ2y a c d x y
      (hGP a ma c mc d md eac ecd ead) (hGP a ma c mc x mx eac ecx eax) (hGP a ma d md x mx ead edx eax) (hGP c mc d md x mx ecd edx ecx) (hGP a ma c mc y my eac ecy eay) (hGP a ma d md y my ead edy eay) (hGP c mc d md y my ecd edy ecy) (hGP a ma x mx y my eax exy eay) (hGP c mc x mx y my ecx exy ecy) (hGP d md x mx y my edx exy edy)
      hconv.2.2.1 hacy i3 i4 s3 s4 q6
    exact ⟨T.1, T.2, i3, i4⟩

/-- `x` cannot be beyond two opposite edges only. -/
theorem step_quad3 (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S))
    {a b c d : ℝ²} (h : HullQuad S a b c d) (s1 : det3 a b x < 0) (s3 : det3 c d x < 0)
    (s2 : 0 < det3 b c x) (s4 : 0 < det3 d a x) : False := by
  obtain ⟨ha, hb, hc, hd, hconv, hin⟩ := h
  have eab : a ≠ b := ne12_of_det3 hconv.1.ne'
  have eac : a ≠ c := ne13_of_det3 hconv.1.ne'
  have ebc : b ≠ c := ne23_of_det3 hconv.1.ne'
  have ead : a ≠ d := ne13_of_det3 hconv.2.1.ne'
  have ebd : b ≠ d := ne23_of_det3 hconv.2.1.ne'
  have ecd : c ≠ d := ne23_of_det3 hconv.2.2.1.ne'
  have exa : x ≠ a := fun e => hx (e ▸ ha)
  have exb : x ≠ b := fun e => hx (e ▸ hb)
  have exc : x ≠ c := fun e => hx (e ▸ hc)
  have exd : x ≠ d := fun e => hx (e ▸ hd)
  have eba := eab.symm; have eca := eac.symm; have ecb := ebc.symm; have eda := ead.symm
  have edb := ebd.symm; have edc := ecd.symm; have eax := exa.symm; have ebx := exb.symm
  have ecx := exc.symm; have edx := exd.symm
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have md := Finset.mem_insert_of_mem (b := x) hd
  exact hullQ3 a b c d x
    (hGP a ma b mb c mc eab ebc eac) (hGP a ma b mb d md eab ebd ead) (hGP a ma c mc d md eac ecd ead) (hGP b mb c mc d md ebc ecd ebd) (hGP a ma b mb x mx eab ebx eax) (hGP a ma c mc x mx eac ecx eax) (hGP b mb c mc x mx ebc ecx ebx) (hGP a ma d md x mx ead edx eax) (hGP b mb d md x mx ebd edx ebx) (hGP c mc d md x mx ecd edx ecx)
    hconv.1 hconv.2.1 hconv.2.2.1 hconv.2.2.2 s1 s3 s2 s4

/-- `x` beyond `a b`, `b c`, `c d`: the hull becomes the triangle `a x d`. -/
theorem step_quad4 (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S))
    {a b c d : ℝ²} (h : HullQuad S a b c d) (s1 : det3 a b x < 0) (s2 : det3 b c x < 0)
    (s3 : det3 c d x < 0) (s4 : 0 < det3 d a x) : HullTri (insert x S) a x d := by
  obtain ⟨ha, hb, hc, hd, hconv, hin⟩ := h
  have eab : a ≠ b := ne12_of_det3 hconv.1.ne'
  have eac : a ≠ c := ne13_of_det3 hconv.1.ne'
  have ebc : b ≠ c := ne23_of_det3 hconv.1.ne'
  have ead : a ≠ d := ne13_of_det3 hconv.2.1.ne'
  have ebd : b ≠ d := ne23_of_det3 hconv.2.1.ne'
  have ecd : c ≠ d := ne23_of_det3 hconv.2.2.1.ne'
  have exa : x ≠ a := fun e => hx (e ▸ ha)
  have exb : x ≠ b := fun e => hx (e ▸ hb)
  have exc : x ≠ c := fun e => hx (e ▸ hc)
  have exd : x ≠ d := fun e => hx (e ▸ hd)
  have eba := eab.symm; have eca := eac.symm; have ecb := ebc.symm; have eda := ead.symm
  have edb := ebd.symm; have edc := ecd.symm; have eax := exa.symm; have ebx := exb.symm
  have ecx := exc.symm; have edx := exd.symm
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have md := Finset.mem_insert_of_mem (b := x) hd
  obtain ⟨q1, q2, q3, q4, q5⟩ := hullQ4 a b c d x
    (hGP a ma b mb c mc eab ebc eac) (hGP a ma b mb d md eab ebd ead) (hGP a ma c mc d md eac ecd ead) (hGP b mb c mc d md ebc ecd ebd) (hGP a ma b mb x mx eab ebx eax) (hGP a ma c mc x mx eac ecx eax) (hGP b mb c mc x mx ebc ecx ebx) (hGP a ma d md x mx ead edx eax) (hGP b mb d md x mx ebd edx ebx) (hGP c mc d md x mx ecd edx ecx)
    hconv.1 hconv.2.1 hconv.2.2.1 hconv.2.2.2 s1 s2 s3 s4
  refine ⟨ma, mx, md, by rw [show det3 a x d = det3 d a x by unfold det3; ring]; exact s4, ?_⟩
  intro y hy hya hyx hyd
  rcases Finset.mem_insert.mp hy with e | hyS
  · exact absurd e hyx
  by_cases hyb : y = b
  · subst hyb; exact ⟨q1, q2, by rw [show det3 d a y = det3 a y d by unfold det3; ring]; exact hconv.2.1⟩
  by_cases hyc : y = c
  · subst hyc; exact ⟨q3, q4, by rw [show det3 d a y = det3 a y d by unfold det3; ring]; exact hconv.2.2.1⟩
  obtain ⟨i1, i2, i3, i4⟩ := hin y hyS hya hyb hyc hyd
  have my := Finset.mem_insert_of_mem (b := x) hyS
  have eay := hya.symm; have eby := Ne.symm hyb; have ecy := Ne.symm hyc; have edy := hyd.symm
  have exy := hyx.symm
  have eya := hya; have eyb := hyb; have eyc := hyc; have eyd := hyd; have eyx := hyx
  have nacy : det3 a c y ≠ 0 := hGP a ma c mc y my eac ecy eay
  have hcax : 0 < det3 c a x := by
    rw [show det3 c a x = -det3 a c x by unfold det3; ring]; linarith only [q5]
  rcases lt_or_gt_of_ne nacy with hacy | hacy
  · have hcay : 0 < det3 c a y := by
      rw [show det3 c a y = -det3 a c y by unfold det3; ring]; linarith only [hacy]
    have T := hullT2y a b c x y
      (hGP a ma b mb c mc eab ebc eac) (hGP a ma b mb x mx eab ebx eax) (hGP a ma c mc x mx eac ecx eax) (hGP b mb c mc x mx ebc ecx ebx) (hGP a ma b mb y my eab eby eay) (hGP a ma c mc y my eac ecy eay) (hGP b mb c mc y my ebc ecy eby) (hGP a ma x mx y my eax exy eay) (hGP b mb x mx y my ebx exy eby) (hGP c mc x mx y my ecx exy ecy)
      hconv.1 i1 i2 hcay s1 s2 hcax
    have T2 := hullQ4y2 a c d x y
      (hGP a ma c mc d md eac ecd ead) (hGP a ma c mc x mx eac ecx eax) (hGP a ma d md x mx ead edx eax) (hGP c mc d md x mx ecd edx ecx) (hGP a ma c mc y my eac ecy eay) (hGP a ma d md y my ead edy eay) (hGP c mc d md y my ecd edy ecy) (hGP a ma x mx y my eax exy eay) (hGP c mc x mx y my ecx exy ecy) (hGP d md x mx y my edx exy edy)
      hconv.2.2.1 T.1 T.2 hcay s3 s4 q5 i3 i4
    exact ⟨T.1, T2, i4⟩
  · have T := hullQ4y a c d x y
      (hGP a ma c mc d md eac ecd ead) (hGP a ma c mc x mx eac ecx eax) (hGP a ma d md x mx ead edx eax) (hGP c mc d md x mx ecd edx ecx) (hGP a ma c mc y my eac ecy eay) (hGP a ma d md y my ead edy eay) (hGP c mc d md y my ecd edy ecy) (hGP a ma x mx y my eax exy eay) (hGP c mc x mx y my ecx exy ecy) (hGP d md x mx y my edx exy edy)
      hconv.2.2.1 hacy i3 i4 s3 s4 q5
    exact ⟨T.1, T.2, i4⟩

theorem step_quad (S : Finset ℝ²) (x : ℝ²) (hx : x ∉ S) (hGP : GenPos (insert x S))
    {a b c d : ℝ²} (h : HullQuad S a b c d) :
    HasConv5 (insert x S) ∨ (∃ a b c, HullTri (insert x S) a b c) ∨
      (∃ a b c d, HullQuad (insert x S) a b c d) := by
  have h' := h
  obtain ⟨ha, hb, hc, hd, hconv, hin⟩ := h'
  have eab : a ≠ b := ne12_of_det3 hconv.1.ne'
  have ebc : b ≠ c := ne23_of_det3 hconv.1.ne'
  have ead : a ≠ d := ne13_of_det3 hconv.2.1.ne'
  have ecd : c ≠ d := ne23_of_det3 hconv.2.2.1.ne'
  have exa : x ≠ a := fun e => hx (e ▸ ha)
  have exb : x ≠ b := fun e => hx (e ▸ hb)
  have exc : x ≠ c := fun e => hx (e ▸ hc)
  have exd : x ≠ d := fun e => hx (e ▸ hd)
  have mx := Finset.mem_insert_self x S
  have ma := Finset.mem_insert_of_mem (b := x) ha
  have mb := Finset.mem_insert_of_mem (b := x) hb
  have mc := Finset.mem_insert_of_mem (b := x) hc
  have md := Finset.mem_insert_of_mem (b := x) hd
  have n1 : det3 a b x ≠ 0 := hGP a ma b mb x mx eab exb.symm exa.symm
  have n2 : det3 b c x ≠ 0 := hGP b mb c mc x mx ebc exc.symm exb.symm
  have n3 : det3 c d x ≠ 0 := hGP c mc d md x mx ecd exd.symm exc.symm
  have n4 : det3 d a x ≠ 0 := hGP d md a ma x mx ead.symm exa.symm exd.symm
  have hsum := det3_add4 a b c d x
  rcases lt_or_gt_of_ne n1 with s1 | s1 <;> rcases lt_or_gt_of_ne n2 with s2 | s2 <;>
    rcases lt_or_gt_of_ne n3 with s3 | s3 <;> rcases lt_or_gt_of_ne n4 with s4 | s4
  · exfalso; linarith only [hsum, hconv.1, hconv.2.2.1, s1, s2, s3, s4]
  · exact Or.inr (Or.inl ⟨a, x, d, step_quad4 S x hx hGP h s1 s2 s3 s4⟩)
  · exact Or.inr (Or.inl ⟨d, x, c, step_quad4 S x hx hGP h.rot.rot.rot s4 s1 s2 s3⟩)
  · exact Or.inr (Or.inr ⟨a, x, c, d, step_quad2 S x hx hGP h s1 s2 s3 s4⟩)
  · exact Or.inr (Or.inl ⟨c, x, b, step_quad4 S x hx hGP h.rot.rot s3 s4 s1 s2⟩)
  · exact absurd (step_quad3 S x hx hGP h s1 s3 s2 s4) id
  · exact Or.inr (Or.inr ⟨d, x, b, c, step_quad2 S x hx hGP h.rot.rot.rot s4 s1 s2 s3⟩)
  · exact Or.inl (step_quad1 S x hx hGP h s1 s2 s3 s4)
  · exact Or.inr (Or.inl ⟨b, x, a, step_quad4 S x hx hGP h.rot s2 s3 s4 s1⟩)
  · exact Or.inr (Or.inr ⟨b, x, d, a, step_quad2 S x hx hGP h.rot s2 s3 s4 s1⟩)
  · exact absurd (step_quad3 S x hx hGP h.rot s2 s4 s3 s1) id
  · exact Or.inl (step_quad1 S x hx hGP h.rot s2 s3 s4 s1)
  · exact Or.inr (Or.inr ⟨c, x, a, b, step_quad2 S x hx hGP h.rot.rot s3 s4 s1 s2⟩)
  · exact Or.inl (step_quad1 S x hx hGP h.rot.rot s3 s4 s1 s2)
  · exact Or.inl (step_quad1 S x hx hGP h.rot.rot.rot s4 s1 s2 s3)
  · refine Or.inr (Or.inr ⟨a, b, c, d, ma, mb, mc, md, hconv, ?_⟩)
    intro y hy hya hyb hyc hyd
    rcases Finset.mem_insert.mp hy with e | hyS
    · subst e; exact ⟨s1, s2, s3, s4⟩
    · exact hin y hyS hya hyb hyc hyd

/- ### The trichotomy -/

theorem hull_trichotomy : ∀ S : Finset ℝ², GenPos S → 3 ≤ S.card →
    HasConv5 S ∨ (∃ a b c, HullTri S a b c) ∨ (∃ a b c d, HullQuad S a b c d) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ h; simp at h
  | @insert x S hx ih =>
    intro hGP hcard
    rw [Finset.card_insert_of_notMem hx] at hcard
    rcases Nat.lt_or_ge S.card 3 with hlt | hge
    · have h2 : S.card = 2 := by omega
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      have hxu : x ≠ u := fun e => hx (by simp [e])
      have hxv : x ≠ v := fun e => hx (by simp [e])
      have n : det3 u v x ≠ 0 := hGP u (by simp) v (by simp) x (by simp) huv hxv.symm hxu.symm
      refine Or.inr (Or.inl ?_)
      rcases lt_or_gt_of_ne n with hn | hn
      · refine ⟨u, x, v, by simp, by simp, by simp, by rw [det3_swap23]; linarith only [hn], ?_⟩
        intro y hy h1 h2 h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> contradiction
      · refine ⟨u, v, x, by simp, by simp, by simp, hn, ?_⟩
        intro y hy h1 h2 h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> contradiction
    · have ih' := ih (hGP.mono (Finset.subset_insert x S)) hge
      rcases ih' with h5 | ⟨a, b, c, h⟩ | ⟨a, b, c, d, h⟩
      · exact Or.inl (h5.mono (Finset.subset_insert _ _))
      · exact step_tri S x hx hGP h
      · exact step_quad S x hx hGP h

end Erdos216.G5
