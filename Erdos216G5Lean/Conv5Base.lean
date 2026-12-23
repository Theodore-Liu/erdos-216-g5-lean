/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Basic

/-!
# W3 base: barycentric identity, extremality, both-sides lemma (for `conv5_of_ten`)
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

/-- Barycentric identity: `det3 d a ·` is affine, so its value at `x` is the barycentric
combination over the triangle `u v t`. -/
lemma det3_bary (d a u v t x : ℝ²) :
    det3 d a x * det3 u v t =
      det3 d a u * det3 v t x + det3 d a v * det3 t u x + det3 d a t * det3 u v x := by
  unfold det3; ring

/-- A point `a` with `u, v, t` strictly on the left of some line `d → a` through it is not strictly
inside the triangle `u v t`. -/
lemma not_inside_of_left {d a u v t : ℝ²} (hu : 0 < det3 d a u) (hv : 0 < det3 d a v)
    (ht : 0 < det3 d a t) : ¬ (0 < det3 u v a ∧ 0 < det3 v t a ∧ 0 < det3 t u a) := by
  rintro ⟨h1, h2, h3⟩
  have g := det3_bary d a u v t a
  have p1 := mul_pos hu h2
  have p2 := mul_pos hv h3
  have p3 := mul_pos ht h1
  simp only [det3_self_second, zero_mul] at g
  linarith only [g, p1, p2, p3]

/-- Both-sides lemma: a line through a point `u` strictly inside the triangle `a b c` cannot have
all three vertices strictly on its left ... -/
lemma not_all_left {a b c u v : ℝ²} (h1 : 0 < det3 a b u) (h2 : 0 < det3 b c u)
    (h3 : 0 < det3 c a u) : ¬ (0 < det3 u v a ∧ 0 < det3 u v b ∧ 0 < det3 u v c) := by
  rintro ⟨k1, k2, k3⟩
  have g := det3_bary u v a b c u
  have p1 := mul_pos k1 h2
  have p2 := mul_pos k2 h3
  have p3 := mul_pos k3 h1
  simp only [det3_self_first, zero_mul] at g
  linarith only [g, p1, p2, p3]

/-- ... nor all three strictly on its right. -/
lemma not_all_right {a b c u v : ℝ²} (h1 : 0 < det3 a b u) (h2 : 0 < det3 b c u)
    (h3 : 0 < det3 c a u) : ¬ (det3 u v a < 0 ∧ det3 u v b < 0 ∧ det3 u v c < 0) := by
  rintro ⟨k1, k2, k3⟩
  have g := det3_bary u v a b c u
  have p1 := mul_neg_of_neg_of_pos k1 h2
  have p2 := mul_neg_of_neg_of_pos k2 h3
  have p3 := mul_neg_of_neg_of_pos k3 h1
  simp only [det3_self_first, zero_mul] at g
  linarith only [g, p1, p2, p3]

/-- Four-term identity for a quadrilateral: the sum of the four edge orientations of `x`. -/
lemma det3_add4 (a b c d x : ℝ²) :
    det3 a b x + det3 b c x + det3 c d x + det3 d a x = det3 a b c + det3 a c d := by
  unfold det3; ring

end Erdos216.G5
