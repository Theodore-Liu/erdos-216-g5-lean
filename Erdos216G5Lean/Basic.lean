/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Defs

/-!
# Definitions and basic lemmas for `g 5 = 10` (Erdős Problem 216, Harborth 1978)

Target (upstream `f7c94ead`):
`(cardSet 5).Nonempty ∧ g 5 = 10`.

## Route
Everything is expressed through the orientation determinant `det3` (twice the signed area), as in
our `g4` proof. A `5`-hole is five points of `P` in counter-clockwise convex position
(`Conv5`: all ten triples positive) with no point of `P` strictly inside (`Inside5`); the single
transfer lemma `pentagon_good` turns that into upstream `HasEmptyConvexNGon 5`.

Upper bound (`10 ∈ cardSet 5`) follows Harborth, *Konvexe Fünfecke in ebenen Punktmengen*,
Elem. Math. 33 (1978) 116-118, read from the GDZ scan:
1. ten points contain a convex pentagon (Harborth cites `f(5) = 9`; we prove the weaker
   ten-point statement by convex-hull layers, `conv5_of_ten`);
2. a convex pentagon with `m ≥ 2` interior points yields one with `≤ m - 2` (line through two
   interior points; one closed half-plane holds three vertices), so there is a convex pentagon
   `F = a b c d e` with at most one interior point `m` (`reduce_interior`);
3. with no interior point `F` is a hole; with one, if some quadrilateral `G_i = {m, P_i, P_{i+1},
   P_{i+2}}` is not convex, `m` with four vertices is a hole (`hole_of_inside_triangle`);
4. otherwise every other point of `P` lies in one of five regions `A_i = (P_i m) ∩ (P_i P_{i+1}) ∩
   (m P_{i+1})` (right half-planes; `region_cover`), and Harborth's case analysis on how the
   remaining four points fall into the `A_i` gives a hole: a point of `A_i` on the inner side of an
   adjacent edge line (`hole_of_outside_B`); three points in one `A_i` (`hole_of_three_in_A`);
   exactly two (`hole_of_two_in_A`); one point in each of four regions (`hole_of_one_each`).
   The last three are Harborth's paragraphs "g(5) ≤ 17", "g(5) ≤ 12", "g(5) ≤ 10".

Lower bound: a nine-point integer configuration with no `5`-hole (found by computer search and
re-verified; Harborth's figure gives another), checked by sign computations; `cardSet` is closed
upwards (remove an extreme point), so `N < 10 → N ∉ cardSet 5`.

Why not a finite check like `g4`: ten labelled points have `2^120` sign patterns; a SAT
refutation (Heule–Scheucher encoding) would need a kernel-checked LRAT replay, which the gate's
no-`ofReduceBool` rule rules out. The five-point oracle `check5` (`decide +kernel` over the
`2^10` Grassmann–Plücker-consistent patterns) is kept for the many small sign facts.

-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

/- ### Orientation determinant (from the `g4` proof) -/


/-- A point of `ℝ²` from its coordinates. -/
noncomputable abbrev pt (x y : ℝ) : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Twice the signed area of the triangle `p q r`. -/
noncomputable def det3 (p q r : ℝ²) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)

@[simp] lemma det3_self_first (p q : ℝ²) : det3 p q p = 0 := by unfold det3; ring
@[simp] lemma det3_self_second (p q : ℝ²) : det3 p q q = 0 := by unfold det3; ring
@[simp] lemma det3_self_12 (p r : ℝ²) : det3 p p r = 0 := by unfold det3; ring
lemma det3_swap12 (p q r : ℝ²) : det3 q p r = -det3 p q r := by unfold det3; ring
lemma det3_swap23 (p q r : ℝ²) : det3 p r q = -det3 p q r := by unfold det3; ring
lemma det3_cyc (p q r : ℝ²) : det3 q r p = det3 p q r := by unfold det3; ring
lemma det3_cyc' (p q r : ℝ²) : det3 r p q = det3 p q r := by unfold det3; ring

/-- Area additivity: the four-point (linear) three-term relation. -/
lemma det3_add (a b c x : ℝ²) : det3 a b x + det3 b c x + det3 c a x = det3 a b c := by
  unfold det3; ring

/-- The five-point Grassmann–Plücker relation. -/
lemma det3_gp (x a b c d : ℝ²) :
    det3 x a b * det3 x c d - det3 x a c * det3 x b d + det3 x a d * det3 x b c = 0 := by
  unfold det3; ring

lemma ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simpa

lemma collinear_of_det3_eq_zero {p q r : ℝ²} (h : det3 p q r = 0) :
    Collinear ℝ ({p, q, r} : Set ℝ²) := by
  by_cases hpq : p = q
  · subst hpq; simp [collinear_pair]
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨q -ᵥ p, ?_⟩
  have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpq (ext2 (by linarith [hc.1]) (by linarith [hc.2]))
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx <;> rw [hx]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · unfold det3 at h
    rcases hne with h0 | h1
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ext2 ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ext2 ?_ ?_⟩
      · simp; field_simp; linear_combination -h
      · simp; field_simp; ring

lemma det3_ne_zero {p q r : ℝ²} (h : ¬ Collinear ℝ ({p, q, r} : Set ℝ²)) : det3 p q r ≠ 0 :=
  fun h0 => h (collinear_of_det3_eq_zero h0)

/-- General position gives nonzero orientation for distinct points of `P`. -/
lemma det3_ne_zero_of_nt {P : Set ℝ²} (hnt : NonTrilinear P) {x y z : ℝ²}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    det3 x y z ≠ 0 :=
  det3_ne_zero (hnt hx hy hz hxy hyz hxz)

/- ### Half-planes and hulls (from the `g4` proof and the Horton work) -/


lemma convex_det3_ge (p q : ℝ²) (c k : ℝ) : Convex ℝ {x | k ≤ det3 p q x * c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have e : det3 p q (a • x + b • y) = a * det3 p q x + b * det3 p q y := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  calc k = a * k + b * k := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (det3 p q x * c) + b * (det3 p q y * c) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by ring

/-- A point strictly on the other side of a line from `T` is outside the hull of `T`. -/
lemma not_mem_hull_of_sep {T : Set ℝ²} {a p q : ℝ²} {c : ℝ}
    (hT : ∀ t ∈ T, 0 ≤ det3 p q t * c) (ha : det3 p q a * c < 0) : a ∉ convexHull ℝ T :=
  fun h => absurd (convexHull_min (t := {x | 0 ≤ det3 p q x * c}) (fun t ht => hT t ht)
    (convex_det3_ge p q c 0) h) (not_le.mpr ha)

/-- A point on a supporting line of `S` is not in the interior of the hull of `S`. -/
lemma not_mem_interior_hull {S : Set ℝ²} {a p q : ℝ²} {c : ℝ} (hpq : p ≠ q) (hc : c ≠ 0)
    (hS : ∀ s ∈ S, det3 p q a * c ≤ det3 p q s * c) : a ∉ interior (convexHull ℝ S) := by
  intro ha
  have hsub : convexHull ℝ S ⊆ {x | det3 p q a * c ≤ det3 p q x * c} :=
    convexHull_min (fun s hs => hS s hs) (convex_det3_ge p q c _)
  have hn : {x | det3 p q a * c ≤ det3 p q x * c} ∈ 𝓝 a :=
    mem_interior_iff_mem_nhds.mp (interior_mono hsub ha)
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ², n = pt (c * (q 1 - p 1)) (-(c * (q 0 - p 0))) := ⟨_, rfl⟩
  have hcont : Continuous (fun t : ℝ => a + t • n) := by fun_prop
  have hpre := hcont.continuousAt.preimage_mem_nhds (x := 0) (by simpa using hn)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have key := hball ht
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at key
  have hN : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    exact hpq (ext2 (by linarith) (by linarith))
  have hexp : det3 p q (a + (ε / 2) • n) * c =
      det3 p q a * c - ε / 2 * c ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
    simp only [det3, hn_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have : 0 < ε / 2 * c ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) :=
    mul_pos (mul_pos (by linarith) hc2) hN
  linarith

lemma continuous_det3 (a b : ℝ²) : Continuous fun w : ℝ² => det3 a b w := by
  unfold det3
  have h0 : Continuous fun w : ℝ² => w 0 := by fun_prop
  have h1 : Continuous fun w : ℝ² => w 1 := by fun_prop
  fun_prop

/-- Points strictly inside the triangle `a b k` lie in its convex hull (barycentric coordinates). -/
lemma mem_convexHull_of_det3_pos {S : Set ℝ²} {a b k w : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    (hk : k ∈ S) (h1 : 0 < det3 a b w) (h2 : 0 < det3 b k w) (h3 : 0 < det3 k a w) :
    w ∈ convexHull ℝ S := by
  set D := det3 a b k with hD
  have hsum : det3 a b w + det3 b k w + det3 k a w = D := by
    rw [hD]; unfold det3; ring
  have hDpos : 0 < D := by linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hconv := convex_convexHull ℝ S
  have hmem : (det3 b k w / D) • a + (det3 k a w / D) • b + (det3 a b w / D) • k
      ∈ convexHull ℝ S := by
    have := hconv.sum_mem (t := (Finset.univ : Finset (Fin 3)))
      (w := ![det3 b k w / D, det3 k a w / D, det3 a b w / D]) (z := ![a, b, k])
      (by intro i _; fin_cases i <;> simp <;> positivity)
      (by simp [Fin.sum_univ_three]; field_simp; linarith)
      (by intro i _; fin_cases i <;> simp <;> apply subset_convexHull <;> assumption)
    simpa [Fin.sum_univ_three] using this
  convert hmem using 1
  have key0 : det3 b k w * a 0 + det3 k a w * b 0 + det3 a b w * k 0 = D * w 0 := by
    rw [hD]; unfold det3; ring
  have key1 : det3 b k w * a 1 + det3 k a w * b 1 + det3 a b w * k 1 = D * w 1 := by
    rw [hD]; unfold det3; ring
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -key0
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -key1

/-- A point strictly inside a triangle (all three orientations positive) is in the interior of
the convex hull of any set containing the triangle's vertices. -/
lemma mem_interior_triangle {S : Set ℝ²} {a b k z : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S)
    (h1 : 0 < det3 a b z) (h2 : 0 < det3 b k z) (h3 : 0 < det3 k a z) :
    z ∈ interior (convexHull ℝ S) := by
  rw [mem_interior]
  refine ⟨{w | 0 < det3 a b w} ∩ {w | 0 < det3 b k w} ∩ {w | 0 < det3 k a w}, ?_, ?_, ?_⟩
  · rintro w ⟨⟨hw1, hw2⟩, hw3⟩
    exact mem_convexHull_of_det3_pos ha hb hk hw1 hw2 hw3
  · exact ((isOpen_lt continuous_const (continuous_det3 a b)).inter
      (isOpen_lt continuous_const (continuous_det3 b k))).inter
      (isOpen_lt continuous_const (continuous_det3 k a))
  · exact ⟨⟨h1, h2⟩, h3⟩

/- ### Pentagons in sign language -/

/-- `a b c d e` are in counter-clockwise convex position: all ten triples are positive. -/
def Conv5 (a b c d e : ℝ²) : Prop :=
  0 < det3 a b c ∧ 0 < det3 a b d ∧ 0 < det3 a b e ∧ 0 < det3 a c d ∧ 0 < det3 a c e ∧
    0 < det3 a d e ∧ 0 < det3 b c d ∧ 0 < det3 b c e ∧ 0 < det3 b d e ∧ 0 < det3 c d e

/-- `x` lies strictly inside the counter-clockwise pentagon `a b c d e`. -/
def Inside5 (a b c d e x : ℝ²) : Prop :=
  0 < det3 a b x ∧ 0 < det3 b c x ∧ 0 < det3 c d x ∧ 0 < det3 d e x ∧ 0 < det3 e a x

/-- `a b c d e` is a `5`-hole of `P`: in `P`, convex, and no point of `P` strictly inside. -/
def IsHole5 (P : Set ℝ²) (a b c d e : ℝ²) : Prop :=
  a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧ e ∈ P ∧ Conv5 a b c d e ∧ ∀ x ∈ P, ¬ Inside5 a b c d e x

/-- Harborth's region `A_i` for the edge `a b` of the pentagon and the interior point `m`:
right of `a → m`, right of `a → b`, right of `m → b`. -/
def InA (a b m x : ℝ²) : Prop := det3 a m x < 0 ∧ det3 a b x < 0 ∧ det3 m b x < 0

/-- Harborth's `B_i ⊆ A_i`: also beyond the extended neighbouring edges `e a` and `b c`. -/
def InB (e a b c m x : ℝ²) : Prop := InA a b m x ∧ det3 e a x < 0 ∧ det3 b c x < 0

/-- All five quadrilaterals `G_i = {m, P_i, P_{i+1}, P_{i+2}}` are convex, i.e. `m` is on the
far side of every short diagonal. -/
def GConv (a b c d e m : ℝ²) : Prop :=
  0 < det3 a c m ∧ 0 < det3 b d m ∧ 0 < det3 c e m ∧ 0 < det3 d a m ∧ 0 < det3 e b m

/-- Cyclic relabelling preserves the sign-language notions (used for all "w.l.o.g. `i = 0`"). -/
lemma conv5_rot {a b c d e : ℝ²} (h : Conv5 a b c d e) : Conv5 b c d e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h7, h8, ?_, h9, ?_, ?_, h10, ?_, ?_, ?_⟩ <;> rw [det3_cyc] <;> assumption

lemma inside5_rot {a b c d e x : ℝ²} (h : Inside5 a b c d e x) : Inside5 b c d e a x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h3, h4, h5, h1⟩

lemma inside5_unrot {a b c d e x : ℝ²} (h : Inside5 b c d e a x) : Inside5 a b c d e x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h5, h1, h2, h3, h4⟩

lemma isHole5_rot {P : Set ℝ²} {a b c d e : ℝ²} (h : IsHole5 P a b c d e) :
    IsHole5 P b c d e a := by
  obtain ⟨ha, hb, hc, hd, he, hconv, hemp⟩ := h
  exact ⟨hb, hc, hd, he, ha, conv5_rot hconv, fun x hx hin => hemp x hx (inside5_unrot hin)⟩

lemma gconv_rot {a b c d e m : ℝ²} (h : GConv a b c d e m) : GConv b c d e a m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h3, h4, h5, h1⟩

/-- A point strictly left of the directed line `p q` is outside the hull of points on or right
of it. -/
lemma vertex_sep {T : Set ℝ²} {v p q : ℝ²} (hpos : 0 < det3 p q v)
    (hT : ∀ t ∈ T, det3 p q t ≤ 0) : v ∉ convexHull ℝ T :=
  not_mem_hull_of_sep (c := -1) (fun t ht => by linarith [hT t ht]) (by linarith)

/-- A point on or right of the directed line `p q` is not interior to the hull of points on or
left of it. -/
lemma edge_sep {S : Set ℝ²} {x p q : ℝ²} (hpq : p ≠ q) (hx : det3 p q x ≤ 0)
    (hS : ∀ s ∈ S, 0 ≤ det3 p q s) : x ∉ interior (convexHull ℝ S) :=
  not_mem_interior_hull (c := 1) hpq one_ne_zero (fun s hs => by linarith [hS s hs])

/-- The transfer lemma: a sign-language `5`-hole is an upstream empty convex pentagon. -/
theorem pentagon_good {P : Set ℝ²} {a b c d e : ℝ²} (h : IsHole5 P a b c d e) :
    HasEmptyConvexNGon 5 P := by
  classical
  obtain ⟨ha, hb, hc, hd, he, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hemp⟩ := h
  have hab : a ≠ b := by rintro rfl; simp at h1
  have hac : a ≠ c := by rintro rfl; simp at h1
  have hbc : b ≠ c := by rintro rfl; simp at h1
  have had : a ≠ d := by rintro rfl; simp at h2
  have hbd : b ≠ d := by rintro rfl; simp at h2
  have hae : a ≠ e := by rintro rfl; simp at h3
  have hbe : b ≠ e := by rintro rfl; simp at h3
  have hcd : c ≠ d := by rintro rfl; simp at h4
  have hce : c ≠ e := by rintro rfl; simp at h5
  have hde : d ≠ e := by rintro rfl; simp at h6
  -- the orientation identities used below
  have k1 : det3 b e a = det3 a b e := by unfold det3; ring
  have k2 : det3 b e c = -det3 b c e := by unfold det3; ring
  have k3 : det3 b e d = -det3 b d e := by unfold det3; ring
  have k4 : det3 c a b = det3 a b c := by unfold det3; ring
  have k5 : det3 c a d = -det3 a c d := by unfold det3; ring
  have k6 : det3 c a e = -det3 a c e := by unfold det3; ring
  have k7 : det3 d b c = det3 b c d := by unfold det3; ring
  have k8 : det3 d b a = -det3 a b d := by unfold det3; ring
  have k9 : det3 d b e = -det3 b d e := by unfold det3; ring
  have k10 : det3 e c d = det3 c d e := by unfold det3; ring
  have k11 : det3 e c a = -det3 a c e := by unfold det3; ring
  have k12 : det3 e c b = -det3 b c e := by unfold det3; ring
  have k13 : det3 a d b = -det3 a b d := by unfold det3; ring
  have k14 : det3 a d c = -det3 a c d := by unfold det3; ring
  have k15 : det3 b c a = det3 a b c := by unfold det3; ring
  have k16 : det3 c d a = det3 a c d := by unfold det3; ring
  have k17 : det3 c d b = det3 b c d := by unfold det3; ring
  have k18 : det3 d e a = det3 a d e := by unfold det3; ring
  have k19 : det3 d e b = det3 b d e := by unfold det3; ring
  have k20 : det3 d e c = det3 c d e := by unfold det3; ring
  have k21 : det3 e a b = det3 a b e := by unfold det3; ring
  have k22 : det3 e a c = det3 a c e := by unfold det3; ring
  have k23 : det3 e a d = det3 a d e := by unfold det3; ring
  refine ⟨{a, b, c, d, e}, ?_, ?_, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]
  · intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with hv | hv | hv | hv | hv <;> rw [hv]
    · refine vertex_sep (p := b) (q := e) (by rw [k1]; exact h3) ?_
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with ⟨h | h | h | h | h, hne⟩ <;> rw [h] at hne ⊢
      · exact absurd rfl hne
      · simp
      · rw [k2]; linarith
      · rw [k3]; linarith
      · simp
    · refine vertex_sep (p := c) (q := a) (by rw [k4]; exact h1) ?_
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with ⟨h | h | h | h | h, hne⟩ <;> rw [h] at hne ⊢
      · simp
      · exact absurd rfl hne
      · simp
      · rw [k5]; linarith
      · rw [k6]; linarith
    · refine vertex_sep (p := d) (q := b) (by rw [k7]; exact h7) ?_
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with ⟨h | h | h | h | h, hne⟩ <;> rw [h] at hne ⊢
      · rw [k8]; linarith
      · simp
      · exact absurd rfl hne
      · simp
      · rw [k9]; linarith
    · refine vertex_sep (p := e) (q := c) (by rw [k10]; exact h10) ?_
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with ⟨h | h | h | h | h, hne⟩ <;> rw [h] at hne ⊢
      · rw [k11]; linarith
      · rw [k12]; linarith
      · simp
      · exact absurd rfl hne
      · simp
    · refine vertex_sep (p := a) (q := d) h6 ?_
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_diff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ht
      rcases ht with ⟨h | h | h | h | h, hne⟩ <;> rw [h] at hne ⊢
      · simp
      · rw [k13]; linarith
      · rw [k14]; linarith
      · simp
      · exact absurd rfl hne
  · intro x hx
    have hne := hemp x hx
    simp only [Inside5, not_and_or, not_lt] at hne
    simp only [Finset.coe_insert, Finset.coe_singleton]
    have memS : ∀ s ∈ ({a, b, c, d, e} : Set ℝ²), s = a ∨ s = b ∨ s = c ∨ s = d ∨ s = e := by
      intro s hs
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    rcases hne with hx' | hx' | hx' | hx' | hx'
    · refine edge_sep hab hx' ?_
      intro s hs
      rcases memS s hs with h | h | h | h | h <;> rw [h]
      · simp
      · simp
      · exact h1.le
      · exact h2.le
      · exact h3.le
    · refine edge_sep hbc hx' ?_
      intro s hs
      rcases memS s hs with h | h | h | h | h <;> rw [h]
      · rw [k15]; exact h1.le
      · simp
      · simp
      · exact h7.le
      · exact h8.le
    · refine edge_sep hcd hx' ?_
      intro s hs
      rcases memS s hs with h | h | h | h | h <;> rw [h]
      · rw [k16]; exact h4.le
      · rw [k17]; exact h7.le
      · simp
      · simp
      · exact h10.le
    · refine edge_sep hde hx' ?_
      intro s hs
      rcases memS s hs with h | h | h | h | h <;> rw [h]
      · rw [k18]; exact h6.le
      · rw [k19]; exact h9.le
      · rw [k20]; exact h10.le
      · simp
      · simp
    · refine edge_sep hae.symm hx' ?_
      intro s hs
      rcases memS s hs with h | h | h | h | h <;> rw [h]
      · simp
      · rw [k21]; exact h3.le
      · rw [k22]; exact h5.le
      · rw [k23]; exact h6.le
      · simp

/- ### Five-point chirotope oracle (from the `g4` proof) -/


/-- Position of the sorted triple `i < j < k` of `Fin 5` among the ten triples. -/
def idx (i j k : Fin 5) : Fin 10 :=
  ⟨(k.val * (k.val - 1) * (k.val - 2) / 6 + j.val * (j.val - 1) / 2 + i.val) % 10,
    Nat.mod_lt _ (by norm_num)⟩

/-- The orientation of an ordered triple, read off the orientations `b` of the sorted triples. -/
def triB (b : Fin 10 → Bool) (i j k : Fin 5) : Bool :=
  if i < j then
    (if j < k then b (idx i j k) else if i < k then !b (idx i k j) else b (idx k i j))
  else
    (if i < k then !b (idx j i k) else if j < k then b (idx j k i) else !b (idx k j i))

/-- The vector of sorted-triple orientations of a ternary Boolean function. -/
abbrev bvOf (s : Fin 5 → Fin 5 → Fin 5 → Bool) : Fin 10 → Bool :=
  ![s 0 1 2, s 0 1 3, s 0 2 3, s 1 2 3, s 0 1 4, s 0 2 4, s 1 2 4, s 0 3 4, s 1 3 4, s 2 3 4]

/-- Sign form of the relation `[xab][xcd] - [xac][xbd] + [xad][xbc] = 0`. -/
def gpc (A B C D E F : Bool) : Bool :=
  !((A == B) && !(C == D) && (E == F)) && !(!(A == B) && (C == D) && !(E == F))

/-- All five three-term Grassmann–Plücker sign conditions. -/
def GPb (b : Fin 10 → Bool) : Bool :=
  gpc (triB b 0 1 2) (triB b 0 3 4) (triB b 0 1 3) (triB b 0 2 4) (triB b 0 1 4) (triB b 0 2 3) &&
  gpc (triB b 1 0 2) (triB b 1 3 4) (triB b 1 0 3) (triB b 1 2 4) (triB b 1 0 4) (triB b 1 2 3) &&
  gpc (triB b 2 0 1) (triB b 2 3 4) (triB b 2 0 3) (triB b 2 1 4) (triB b 2 0 4) (triB b 2 1 3) &&
  gpc (triB b 3 0 1) (triB b 3 2 4) (triB b 3 0 2) (triB b 3 1 4) (triB b 3 0 4) (triB b 3 1 2) &&
  gpc (triB b 4 0 1) (triB b 4 2 3) (triB b 4 0 2) (triB b 4 1 3) (triB b 4 0 3) (triB b 4 1 2)

lemma bvOf_idx (s : Fin 5 → Fin 5 → Fin 5 → Bool) (a b c : Fin 5) (h1 : a < b) (h2 : b < c) :
    bvOf s (idx a b c) = s a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 <;> rfl

lemma triB_bvOf (s : Fin 5 → Fin 5 → Fin 5 → Bool)
    (h12 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s j i k = !s i j k)
    (h23 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k j = !s i j k)
    (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    triB (bvOf s) i j k = s i j k := by
  unfold triB
  by_cases a : i < j
  · rw [ite_eq_left a]
    by_cases b : j < k
    · rw [ite_eq_left b, bvOf_idx s i j k a b]
    · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
      rw [ite_eq_right b]
      by_cases c : i < k
      · rw [ite_eq_left c, bvOf_idx s i k j c kj, h23 i j k hij hjk hik, Bool.not_not]
      · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
        rw [ite_eq_right c, bvOf_idx s k i j ki a, h12 i k j hik (Ne.symm hjk) hij,
          h23 i j k hij hjk hik, Bool.not_not]
  · have ji : j < i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hij)
    rw [ite_eq_right a]
    by_cases c : i < k
    · rw [ite_eq_left c, bvOf_idx s j i k ji c, h12 i j k hij hjk hik, Bool.not_not]
    · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
      rw [ite_eq_right c]
      by_cases b : j < k
      · rw [ite_eq_left b, bvOf_idx s j k i b ki, h23 j i k (Ne.symm hij) hik hjk,
          h12 i j k hij hjk hik, Bool.not_not]
      · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
        rw [ite_eq_right b, bvOf_idx s k j i kj ji, h12 j k i hjk (Ne.symm hik) (Ne.symm hij),
          h23 j i k (Ne.symm hij) hik hjk, h12 i j k hij hjk hik]
        simp

lemma neg_dec {x : ℝ} (hx : x ≠ 0) : decide (0 < -x) = !decide (0 < x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : 0 < -x := by linarith
    simp [h1, (lt_asymm h)]
  · have h1 : ¬ 0 < -x := by linarith
    simp [h1, h]

lemma beq_dec {α β : ℝ} (h1 : α ≠ 0) (h2 : β ≠ 0) :
    (decide (0 < α) == decide (0 < β)) = decide (0 < α * β) := by
  rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb
  · simp [(lt_asymm ha), (lt_asymm hb), mul_pos_of_neg_of_neg ha hb]
  · simp [(lt_asymm ha), hb, (lt_asymm (mul_neg_of_neg_of_pos ha hb))]
  · simp [ha, (lt_asymm hb), (lt_asymm (mul_neg_of_pos_of_neg ha hb))]
  · simp [ha, hb, mul_pos ha hb]

lemma bne_real {α β : ℝ} (h1 : α ≠ 0) (h2 : β ≠ 0)
    (h : (decide (0 < α) != decide (0 < β)) = true) : α * β < 0 := by
  rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb <;>
    simp [ha, hb, (lt_asymm ha), (lt_asymm hb)] at h <;> nlinarith

lemma beq_real {α β : ℝ} (h1 : α ≠ 0) (h2 : β ≠ 0)
    (h : (decide (0 < α) == decide (0 < β)) = true) : 0 < α * β := by
  rw [beq_dec h1 h2] at h
  simpa using h

lemma gp_real (x a b c d : ℝ²) (h1 : det3 x a b ≠ 0) (h2 : det3 x c d ≠ 0)
    (h3 : det3 x a c ≠ 0) (h4 : det3 x b d ≠ 0) (h5 : det3 x a d ≠ 0) (h6 : det3 x b c ≠ 0) :
    gpc (decide (0 < det3 x a b)) (decide (0 < det3 x c d)) (decide (0 < det3 x a c))
      (decide (0 < det3 x b d)) (decide (0 < det3 x a d)) (decide (0 < det3 x b c)) = true := by
  have hid := det3_gp x a b c d
  unfold gpc
  rw [beq_dec h1 h2, beq_dec h3 h4, beq_dec h5 h6]
  by_cases hp : 0 < det3 x a b * det3 x c d <;> by_cases hq : 0 < det3 x a c * det3 x b d <;>
    by_cases hr : 0 < det3 x a d * det3 x b c <;> simp [hp, hq, hr]
  · linarith
  · have : det3 x a b * det3 x c d ≠ 0 := mul_ne_zero h1 h2
    have : det3 x a c * det3 x b d ≠ 0 := mul_ne_zero h3 h4
    have : det3 x a d * det3 x b c ≠ 0 := mul_ne_zero h5 h6
    have hp' : det3 x a b * det3 x c d < 0 := lt_of_le_of_ne (not_lt.mp hp) ‹_›
    have hr' : det3 x a d * det3 x b c < 0 := lt_of_le_of_ne (not_lt.mp hr) ‹_›
    linarith

/-- The sign vector of five real points. -/
noncomputable def signs5 (p : Fin 5 → ℝ²) : Fin 10 → Bool :=
  bvOf fun i j k => decide (0 < det3 (p i) (p j) (p k))

/-- `triB` reads the true orientation of any ordered triple off the sign vector. -/
theorem triB_signs5 (p : Fin 5 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    triB (signs5 p) i j k = decide (0 < det3 (p i) (p j) (p k)) := by
  let s : Fin 5 → Fin 5 → Fin 5 → Bool := fun i j k => decide (0 < det3 (p i) (p j) (p k))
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
  exact triB_bvOf s h12 h23 i j k hij hjk hik

/-- Five real points in general position have a Grassmann–Plücker-consistent sign vector.
Together with `theorem check5 : ∀ b, GPb b = true → Q b = true := by decide +kernel` for any
Boolean `Q`, this proves every sign fact about five points that holds in all chirotopes. -/
theorem gp_signs5 (p : Fin 5 → ℝ²)
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (p i) (p j) (p k) ≠ 0) :
    GPb (signs5 p) = true := by
  have hlink := triB_signs5 p hD
  simp (disch := decide) only [GPb, hlink]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact gp_real _ _ _ _ _ (hD _ _ _ (by decide) (by decide) (by decide))
      (hD _ _ _ (by decide) (by decide) (by decide)) (hD _ _ _ (by decide) (by decide) (by decide))
      (hD _ _ _ (by decide) (by decide) (by decide)) (hD _ _ _ (by decide) (by decide) (by decide))
      (hD _ _ _ (by decide) (by decide) (by decide))

/- ### Upper bound: Harborth's proof -/

/- Sign division helpers (kept separate so the big proofs do not call `nlinarith`). -/

lemma pos_of_mul_pos_pos {A X : ℝ} (hA : 0 < A) (h : 0 < A * X) : 0 < X := by
  by_contra hX
  push_neg at hX
  nlinarith

lemma pos_of_mul_pos_pos' {A X : ℝ} (hA : 0 < A) (h : 0 < X * A) : 0 < X :=
  pos_of_mul_pos_pos hA (by rw [mul_comm]; exact h)

lemma neg_of_mul_neg_pos {A X : ℝ} (hA : 0 < A) (h : A * X < 0) : X < 0 := by
  by_contra hX
  push_neg at hX
  nlinarith

lemma neg_of_mul_pos_neg {A X : ℝ} (hA : A < 0) (h : 0 < A * X) : X < 0 := by
  by_contra hX
  push_neg at hX
  nlinarith

/-- If the unique interior point `m` of `F = a b c d e` lies inside the triangle `a b c`
(`G_0` not convex), then `a m c d e` is a hole. -/
theorem hole_of_inside_triangle {P : Set ℝ²} {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (htri : det3 a c m < 0) :
    IsHole5 P a m c d e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  have e1 : det3 a m c = -det3 a c m := by unfold det3; ring
  have e2 : det3 a m d = -det3 a d m := by unfold det3; ring
  have e3 : det3 a m e = -det3 a e m := by unfold det3; ring
  have e4 : det3 m c d = det3 c d m := by unfold det3; ring
  have e5 : det3 m c e = det3 c e m := by unfold det3; ring
  have e6 : det3 m d e = det3 d e m := by unfold det3; ring
  have c1 : det3 c a b = det3 a b c := by unfold det3; ring
  have c2 : det3 c a e = -det3 a c e := by unfold det3; ring
  have c3 : det3 c b m = -det3 b c m := by unfold det3; ring
  have c4 : det3 c a m = -det3 a c m := by unfold det3; ring
  have c5 : det3 c b e = -det3 b c e := by unfold det3; ring
  have hcab : 0 < det3 c a b := by rw [c1]; exact h1
  -- `m` is right of `a → d` and of `a → e` (Grassmann–Plücker at `a`)
  have hadm : det3 a d m < 0 := by
    have g := det3_gp a b c d m
    have p : det3 a b d * det3 a c m < 0 := mul_neg_of_pos_of_neg h2 htri
    have q : 0 < det3 a b m * det3 a c d := mul_pos i1 h4
    exact neg_of_mul_neg_pos h1 (by linarith only [g, p, q])
  have haem : det3 a e m < 0 := by
    have g := det3_gp a b c e m
    have p : det3 a b e * det3 a c m < 0 := mul_neg_of_pos_of_neg h3 htri
    have q : 0 < det3 a b m * det3 a c e := mul_pos i1 h5
    exact neg_of_mul_neg_pos h1 (by linarith only [g, p, q])
  -- `m` is left of `c → e`
  have hcem : 0 < det3 c e m := by
    have g := det3_gp c a b e m
    have p1 : 0 < det3 c a e * det3 c b m := by
      rw [c2, c3, neg_mul_neg]; exact mul_pos h5 i2
    have p2 : det3 c a m * det3 c b e < 0 := by
      rw [c4, c5, neg_mul_neg]; exact mul_neg_of_neg_of_pos htri h8
    exact pos_of_mul_pos_pos hcab (by linarith only [g, p1, p2])
  refine ⟨ha, hm, hc, hd, he, ⟨by rw [e1]; linarith only [htri], by rw [e2]; linarith only [hadm],
    by rw [e3]; linarith only [haem], h4, h5, h6, by rw [e4]; exact i3, by rw [e5]; exact hcem,
    by rw [e6]; exact i4, h10⟩, ?_⟩
  intro x hx hxin
  obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
  -- a point inside `a m c d e` is inside `a b c d e`
  have habx : 0 < det3 a b x := by
    rcases le_or_gt 0 (det3 a c x) with hcase | hcase
    · have g := det3_gp a b c e x
      have haex : det3 a e x < 0 := by
        have : det3 a e x = -det3 e a x := by unfold det3; ring
        linarith only [this, j5]
      have p1 : det3 a b c * det3 a e x < 0 := mul_neg_of_pos_of_neg h1 haex
      have p2 : 0 ≤ det3 a b e * det3 a c x := mul_nonneg h3.le hcase
      exact pos_of_mul_pos_pos' h5 (by linarith only [g, p1, p2])
    · have g := det3_gp a m c b x
      have hamb : det3 a m b < 0 := by
        have : det3 a m b = -det3 a b m := by unfold det3; ring
        linarith only [this, i1]
      have hacb : det3 a c b < 0 := by
        have : det3 a c b = -det3 a b c := by unfold det3; ring
        linarith only [this, h1]
      have p1 : 0 < det3 a m b * det3 a c x := mul_pos_of_neg_of_neg hamb hcase
      have p2 : det3 a m x * det3 a c b < 0 := mul_neg_of_pos_of_neg j1 hacb
      have hamc : 0 < det3 a m c := by rw [e1]; linarith only [htri]
      exact pos_of_mul_pos_pos hamc (by linarith only [g, p1, p2])
  have hbcx : 0 < det3 b c x := by
    have hcbx' : det3 c b x = -det3 b c x := by unfold det3; ring
    rcases le_or_gt 0 (det3 c a x) with hcase | hcase
    · have g := det3_gp c m a b x
      have hcma : det3 c m a < 0 := by
        have : det3 c m a = det3 a c m := by unfold det3; ring
        linarith only [this, htri]
      have hcmb : 0 < det3 c m b := by
        have : det3 c m b = det3 b c m := by unfold det3; ring
        linarith only [this, i2]
      have hcmx : det3 c m x < 0 := by
        have : det3 c m x = -det3 m c x := by unfold det3; ring
        linarith only [this, j2]
      have p1 : 0 ≤ det3 c m b * det3 c a x := mul_nonneg hcmb.le hcase
      have p2 : det3 c m x * det3 c a b < 0 := mul_neg_of_neg_of_pos hcmx hcab
      have hcbx : det3 c b x < 0 := neg_of_mul_pos_neg hcma (by linarith only [g, p1, p2])
      linarith only [hcbx', hcbx]
    · have g := det3_gp c d a b x
      have hcda : 0 < det3 c d a := by
        have : det3 c d a = det3 a c d := by unfold det3; ring
        linarith only [this, h4]
      have hcdb : 0 < det3 c d b := by
        have : det3 c d b = det3 b c d := by unfold det3; ring
        linarith only [this, h7]
      have p1 : det3 c d b * det3 c a x < 0 := mul_neg_of_pos_of_neg hcdb hcase
      have p2 : 0 < det3 c d x * det3 c a b := mul_pos j3 hcab
      have hcbx : det3 c b x < 0 := neg_of_mul_neg_pos hcda (by linarith only [g, p1, p2])
      linarith only [hcbx', hcbx]
  have hxm := huniq x hx ⟨habx, hbcx, j3, j4, j5⟩
  rw [hxm] at j1
  simp at j1

/- ### Lower bound -/

/-- Nine points with no `5`-hole (computer search, re-verified exactly; layers `3, 3, 3`).
Checked by signs: each of the `126` five-subsets is either not in convex position (a vertex
inside the triangle of three others, `mem_convexHull_of_det3_pos`) or has another point inside
(`mem_interior_triangle`). -/
noncomputable def nine : Finset ℝ² :=
  {pt 29 40, pt 20 33, pt 13 25, pt 40 4, pt 18 17, pt 22 26, pt 6 24, pt 3 25, pt 11 28}

end Erdos216.G5
