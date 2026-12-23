/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Defs
public import Erdos216G5Lean.Conv5OfTen
public import Erdos216G5Lean.FCApi

/-!
# Harborth's case analysis and the lower bound: `g 5 = 10`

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

namespace Erdos216.G5C

open Erdos216.G5 hiding det3_bary det3_swap12 not_all_left not_all_right

/- ### Orientation determinant (from the `g4` proof) -/

/- ### Half-planes and hulls (from the `g4` proof and the Horton work) -/

/- ### Pentagons in sign language -/

/- ### Five-point chirotope oracle (from the `g4` proof) -/

/- ### Upper bound: Harborth's proof -/

/- Sign division helpers (kept separate so the big proofs do not call `nlinarith`). -/

/- ### Lower bound -/

/- ===== from lower.lean ===== -/

/-
Worker W1 node file for the blueprint: nodes
`lem:nine_points` (`nine_card`, `nine_nonTrilinear`, `nine_no_hole`), `lem:cardSet_upward` and
`thm:lower` (`not_mem_cardSet_five_of_lt_ten`). Statements frozen from the blueprint; the
definitions `pt`, `det3`, `nine` and the hull lemmas are copied verbatim from it (nodes
`lem:det3_basic`, `lem:hull_sep`). `pt_ne`/`not_collinear_pt` come from our `g4` proof.

Informal source: Harborth, *Konvexe Fünfecke in ebenen Punktmengen*, Elem. Math. 33 (1978)
116-118, lower bound `g(5) ≥ 10` by a nine-point configuration without an empty convex pentagon.
Our nine integer points were found by search and are checked here by exact orientation signs:
for each of the `126` five-subsets `S`, some point of the nine (a vertex of `S` or not) is
strictly inside a triangle on three points of `S`, hence in `interior (convexHull S)`, which
`HasEmptyConvexNGon` forbids for every point of the set. `cardSet k` is closed upwards: among
`N + 1` points keep the `N` with smallest `x`; the hull of any hole among them lies in the closed
half-plane left of the removed point, so its interior misses that point.

No `sorry`, `native_decide`, or extra axioms.
-/

open EuclideanGeometry Topology

/- ### Copied verbatim from Blueprint.lean (`lem:det3_basic`, `lem:hull_sep`) -/

lemma det3_swap12 (p q r : ℝ²) : det3 q p r = -det3 p q r := by unfold det3; ring

/- ### Helpers from the `g4` proof -/

lemma pt_ne {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) : pt a b ≠ pt c d := by
  intro e
  have h0 := congrArg (fun p : ℝ² => p 0) e
  have h1 := congrArg (fun p : ℝ² => p 1) e
  simp at h0 h1
  tauto

/-- Three points with a nonzero determinant are not collinear. -/
lemma not_collinear_pt {a b c d e f : ℝ}
    (h : (c - a) * (f - b) - (e - a) * (d - b) ≠ 0) :
    ¬ Collinear ℝ ({pt a b, pt c d, pt e f} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := pt a b) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (pt c d) (by simp)
  obtain ⟨s, hs⟩ := hv (pt e f) (by simp)
  have h1 := congrArg (fun p : ℝ² => p 0) hr
  have h2 := congrArg (fun p : ℝ² => p 1) hr
  have h3 := congrArg (fun p : ℝ² => p 0) hs
  have h4 := congrArg (fun p : ℝ² => p 1) hs
  simp at h1 h2 h3 h4
  apply h
  rw [h1, h2, h3, h4]
  ring

/- ### `lem:cardSet_upward` -/

/-- Among `N + k` points one can choose `N` with smallest first coordinate. -/
lemma exists_low_subset (k : ℕ) : ∀ (P : Finset ℝ²) (N : ℕ), P.card = N + k →
    ∃ T ⊆ P, T.card = N ∧ ∀ t ∈ T, ∀ p ∈ P, p ∉ T → t 0 ≤ p 0 := by
  induction k with
  | zero =>
    intro P N h
    exact ⟨P, subset_rfl, by simpa using h, fun t _ p hp hpn => absurd hp hpn⟩
  | succ k ih =>
    intro P N h
    have hne : P.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image P (fun x => x 0) hne
    obtain ⟨T, hTsub, hTcard, hT⟩ :=
      ih (P.erase m) N (by rw [Finset.card_erase_of_mem hm]; omega)
    refine ⟨T, hTsub.trans (Finset.erase_subset m P), hTcard, ?_⟩
    intro t ht p hp hpT
    by_cases hpm : p = m
    · subst hpm
      exact hmax t (Finset.mem_of_mem_erase (hTsub ht))
    · exact hT t ht p (Finset.mem_erase.mpr ⟨hpm, hp⟩) hpT

/-- If every point of `Q` has first coordinate `≤ a 0`, then `a` is not interior to the hull
of `Q` (the vertical line through `a` supports the hull). -/
lemma not_mem_interior_of_coord_le {Q : Set ℝ²} {a : ℝ²} (hQ : ∀ q ∈ Q, q 0 ≤ a 0) :
    a ∉ interior (convexHull ℝ Q) := by
  refine not_mem_interior_hull (p := pt 0 0) (q := pt 0 1) (c := 1)
    (pt_ne (Or.inr (by norm_num))) one_ne_zero ?_
  intro s hs
  have := hQ s hs
  simp only [det3, mul_one]
  simp
  linarith

/-- `cardSet k` is upward closed (general form). -/
theorem cardSet_mono {k N M : ℕ} (hN : N ∈ cardSet k) (hNM : N ≤ M) : M ∈ cardSet k := by
  intro P hP hnt
  obtain ⟨T, hTP, hTc, hT⟩ := exists_low_subset (M - N) P N (by omega)
  have hTP' : (T : Set ℝ²) ⊆ (P : Set ℝ²) := by exact_mod_cast hTP
  have hntT : NonTrilinear (T : Set ℝ²) := hnt.mono hTP'
  obtain ⟨S, hSc, hST, hconv, hemp⟩ := hN T hTc hntT
  refine ⟨S, hSc, hST.trans hTP', hconv, ?_⟩
  intro p hp
  by_cases hpT : p ∈ T
  · exact hemp p (by exact_mod_cast hpT)
  · apply not_mem_interior_of_coord_le
    intro s hs
    exact hT s (by exact_mod_cast hST hs) p (by exact_mod_cast hp) hpT

/-- `cardSet k` is closed upwards: remove a lexicographically extreme point of `N + 1` points;
the hole of the remaining `N` stays empty because the removed point is outside their hull. -/
theorem cardSet_upward (k N : ℕ) (hN : N ∈ cardSet k) : N + 1 ∈ cardSet k :=
  cardSet_mono hN (Nat.le_succ N)

/- ### `lem:nine_points` -/

/-- Integer orientation determinant. -/
def idet (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

/-- `a` is strictly inside the triangle `b c d` (either orientation). -/
def inTri (a b c d : ℤ × ℤ) : Prop :=
  (0 < idet b c a ∧ 0 < idet c d a ∧ 0 < idet d b a) ∨
    (idet b c a < 0 ∧ idet c d a < 0 ∧ idet d b a < 0)

instance (a b c d : ℤ × ℤ) : Decidable (inTri a b c d) := by unfold inTri; infer_instance

/-- The nine points, as integers. -/
def pts : Fin 9 → ℤ × ℤ :=
  ![(29, 40), (20, 33), (13, 25), (40, 4), (18, 17), (22, 26), (6, 24), (3, 25), (11, 28)]

theorem pts_inj : ∀ i j : Fin 9, i ≠ j → pts i ≠ pts j := by decide

theorem pts_gp : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → idet (pts i) (pts j) (pts k) ≠ 0 := by
  decide +kernel

/-- Every 5-subset has a point of the nine strictly inside one of its triangles. -/
theorem check : ∀ T ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5,
    ∃ p : Fin 9, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, inTri (pts p) (pts b) (pts c) (pts d) := by
  decide +kernel

/-- The nine points in `ℝ²`, indexed. -/
noncomputable abbrev P (i : Fin 9) : ℝ² := pt ((pts i).1 : ℝ) ((pts i).2 : ℝ)

lemma det3_P (i j k : Fin 9) : det3 (P i) (P j) (P k) = (idet (pts i) (pts j) (pts k) : ℝ) := by
  simp only [det3, idet, P, pt]
  simp

lemma P_inj : Function.Injective P := by
  intro i j h
  by_contra hij
  apply pts_inj i j hij
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp at h0 h1
  exact Prod.ext h0 h1

lemma nine_eq : nine = Finset.univ.image P := by
  rw [show (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} from by decide]
  simp only [Finset.image_insert, Finset.image_singleton]
  simp [nine, P, pts]

theorem nine_card : nine.card = 9 := by
  rw [nine_eq, Finset.card_image_of_injective _ P_inj]
  simp

lemma mem_nine (i : Fin 9) : P i ∈ nine := by
  rw [nine_eq]; exact Finset.mem_image_of_mem P (Finset.mem_univ i)

theorem nine_nonTrilinear : NonTrilinear (nine : Set ℝ²) := by
  rw [nine_eq]
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
  have hij : i ≠ j := fun h => hxy (congrArg P h)
  have hjk : j ≠ k := fun h => hyz (congrArg P h)
  have hik : i ≠ k := fun h => hxz (congrArg P h)
  have hd := pts_gp i j k hij hjk hik
  unfold idet at hd
  exact not_collinear_pt (by exact_mod_cast hd)

theorem nine_no_hole : ¬ HasEmptyConvexNGon 5 (nine : Set ℝ²) := by
  rintro ⟨S, hS5, hSsub, -, hempty⟩
  rw [nine_eq] at hSsub hempty
  let T : Finset (Fin 9) := Finset.univ.filter (fun i => P i ∈ S)
  have hS : S = T.image P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ :=
        Finset.mem_image.mp (Finset.mem_coe.mp (hSsub (Finset.mem_coe.mpr hx)))
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
  have hT5 : T.card = 5 := by
    rw [← Finset.card_image_of_injective T P_inj, ← hS, hS5]
  obtain ⟨p, b, hb, c, hc, d, hd, htri⟩ :=
    check T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT5⟩)
  have hb' : P b ∈ (S : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_filter.mp hb).2
  have hc' : P c ∈ (S : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_filter.mp hc).2
  have hd' : P d ∈ (S : Set ℝ²) := Finset.mem_coe.mpr (Finset.mem_filter.mp hd).2
  have hint : P p ∈ interior (convexHull ℝ (S : Set ℝ²)) := by
    rcases htri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact mem_interior_triangle hb' hc' hd' (by rw [det3_P]; exact_mod_cast h1)
        (by rw [det3_P]; exact_mod_cast h2) (by rw [det3_P]; exact_mod_cast h3)
    · have h1' : (idet (pts b) (pts c) (pts p) : ℝ) < 0 := by exact_mod_cast h1
      have h2' : (idet (pts c) (pts d) (pts p) : ℝ) < 0 := by exact_mod_cast h2
      have h3' : (idet (pts d) (pts b) (pts p) : ℝ) < 0 := by exact_mod_cast h3
      refine mem_interior_triangle hb' hd' hc' ?_ ?_ ?_ <;> rw [det3_swap12, det3_P] <;> linarith
  exact hempty (P p) (Finset.mem_coe.mpr (Finset.mem_image_of_mem P (Finset.mem_univ p))) hint

/- ### `thm:lower` -/

theorem nine_not_mem : 9 ∉ cardSet 5 :=
  fun h => nine_no_hole (h nine nine_card nine_nonTrilinear)

theorem not_mem_cardSet_five_of_lt_ten {N : ℕ} (hN : N < 10) : N ∉ cardSet 5 :=
  fun h => nine_not_mem (cardSet_mono h (by omega))

/- ===== from hole_of_one_each.lean ===== -/

/-
Worker W1 node file for the blueprint: node
`lem:hole_of_one_each` (Harborth's last paragraph, "g(5) ≤ 10"). Statement frozen from the
blueprint; definitions and the lemmas `det3_*`, `conv5_rot`, `pos_of_mul_pos_pos`, ... are
copied verbatim from it (nodes `lem:det3_basic`, `lem:conv5_rot`).

Source: Harborth, *Konvexe Fünfecke in ebenen Punktmengen*, Elem. Math. 33 (1978) 116-118, last
paragraph: with one point `Q_j` in each of `B_{i+2}, B_{i+1}, B_i, B_{i-1}`, the pentagon
`{Q_i, Q_{i+1}, P_{i+1}, P_i, Q_{i-1}}` or its mirror image `{Q_i, Q_{i+1}, Q_{i+2}, P_{i+2}, P_{i+1}}`
is an empty convex pentagon. Here `i = 0`: `a b c d e`, `m`, `q0 ∈ B_0`, `q1 ∈ B_1`, `q2 ∈ B_2`,
`q4 ∈ B_4`, and the candidates are `q0 q1 b a q4` and `q0 q1 q2 c b`.

No `sorry`, `native_decide`, or extra axioms.
-/

open EuclideanGeometry Topology

/- ### Copied verbatim from Blueprint.lean -/

lemma pos_of_mul_neg_neg {A X : ℝ} (hA : A < 0) (h : A * X < 0) : 0 < X := by
  by_contra hX
  push Not at hX
  nlinarith

lemma neg_of_mul_neg_pos' {A X : ℝ} (hA : 0 < A) (h : X * A < 0) : X < 0 :=
  neg_of_mul_neg_pos hA (by rw [mul_comm]; exact h)

lemma neg_of_mul_pos_neg' {A X : ℝ} (hA : A < 0) (h : 0 < X * A) : X < 0 :=
  neg_of_mul_pos_neg hA (by rw [mul_comm]; exact h)

lemma pos_of_mul_neg_neg' {A X : ℝ} (hA : A < 0) (h : X * A < 0) : 0 < X :=
  pos_of_mul_neg_neg hA (by rw [mul_comm]; exact h)

/- ### Helpers for `hole_of_one_each` -/

/-- Points strictly beyond the edge `a b` (and in general position with respect to the rays from
`m`) lie in one of the five regions `A_i`. The three rays `m → a, m → c, m → d` positively span
the plane because `m` is inside the triangle `a c d` (`GConv`), so some consecutive pair of rays
`m → P_i, m → P_{i+1}` has `x` in its wedge; the wedge minus the triangle `m P_i P_{i+1}` is
beyond `P_i P_{i+1}`, by Cramer's rule applied to the affine function `det3 a b ·`. -/
lemma inA_of_beyond {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (hG : GConv a b c d e m) (hx : det3 a b x < 0)
    (na : det3 m a x ≠ 0) (nb : det3 m b x ≠ 0) (nc : det3 m c x ≠ 0) (nd : det3 m d x ≠ 0)
    (ne : det3 m e x ≠ 0) :
    InA a b m x ∨ InA b c m x ∨ InA c d m x ∨ InA d e m x ∨ InA e a m x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  -- the three-ray relation at `m` for the triangle `a c d`
  have rel : det3 m c d * det3 m a x + det3 m d a * det3 m c x + det3 m a c * det3 m d x = 0 := by
    unfold det3; ring
  have hmcd : 0 < det3 m c d := by rw [det3_cyc']; exact i3
  have hmda : 0 < det3 m d a := by rw [det3_cyc']; exact g4
  have hmac : 0 < det3 m a c := by rw [det3_cyc']; exact g1
  have hmbc : 0 < det3 m b c := by rw [det3_cyc']; exact i2
  have hmde : 0 < det3 m d e := by rw [det3_cyc']; exact i4
  have hmea : 0 < det3 m e a := by rw [det3_cyc']; exact i5
  -- Cramer identities: `det3 a b x` through the wedge `m u v`
  have kbc : det3 a b x * det3 m b c = det3 b c x * det3 a b m + det3 m b x * det3 a b c := by
    unfold det3; ring
  have kcd : det3 a b x * det3 m c d =
      det3 c d x * det3 a b m + (-det3 m d x) * det3 a b c + det3 m c x * det3 a b d := by
    unfold det3; ring
  have kde : det3 a b x * det3 m d e =
      det3 d e x * det3 a b m + (-det3 m e x) * det3 a b d + det3 m d x * det3 a b e := by
    unfold det3; ring
  have kea : det3 a b x * det3 m e a = det3 e a x * det3 a b m + (-det3 m a x) * det3 a b e := by
    unfold det3; ring
  -- the five wedges
  have Wab : 0 < det3 m a x → det3 m b x < 0 → InA a b m x := by
    intro sa sb
    refine ⟨?_, hx, sb⟩
    rw [det3_swap12]; linarith
  have Wbc : 0 < det3 m b x → det3 m c x < 0 → InA b c m x := by
    intro sb sc
    have hbcx : det3 b c x < 0 := by
      by_contra hc
      push Not at hc
      have p1 : 0 ≤ det3 b c x * det3 a b m := mul_nonneg hc i1.le
      have p2 : 0 < det3 m b x * det3 a b c := mul_pos sb h1
      have p3 : det3 a b x * det3 m b c < 0 := mul_neg_of_neg_of_pos hx hmbc
      linarith
    refine ⟨?_, hbcx, sc⟩
    rw [det3_swap12]; linarith
  have Wcd : 0 < det3 m c x → det3 m d x < 0 → InA c d m x := by
    intro sc sd
    have hcdx : det3 c d x < 0 := by
      by_contra hc
      push Not at hc
      have p1 : 0 ≤ det3 c d x * det3 a b m := mul_nonneg hc i1.le
      have p2 : 0 < (-det3 m d x) * det3 a b c := mul_pos (by linarith) h1
      have p3 : 0 < det3 m c x * det3 a b d := mul_pos sc h2
      have p4 : det3 a b x * det3 m c d < 0 := mul_neg_of_neg_of_pos hx hmcd
      linarith
    refine ⟨?_, hcdx, sd⟩
    rw [det3_swap12]; linarith
  have Wde : 0 < det3 m d x → det3 m e x < 0 → InA d e m x := by
    intro sd se
    have hdex : det3 d e x < 0 := by
      by_contra hc
      push Not at hc
      have p1 : 0 ≤ det3 d e x * det3 a b m := mul_nonneg hc i1.le
      have p2 : 0 < (-det3 m e x) * det3 a b d := mul_pos (by linarith) h2
      have p3 : 0 < det3 m d x * det3 a b e := mul_pos sd h3
      have p4 : det3 a b x * det3 m d e < 0 := mul_neg_of_neg_of_pos hx hmde
      linarith
    refine ⟨?_, hdex, se⟩
    rw [det3_swap12]; linarith
  have Wea : 0 < det3 m e x → det3 m a x < 0 → InA e a m x := by
    intro se sa
    have heax : det3 e a x < 0 := by
      by_contra hc
      push Not at hc
      have p1 : 0 ≤ det3 e a x * det3 a b m := mul_nonneg hc i1.le
      have p2 : 0 < (-det3 m a x) * det3 a b e := mul_pos (by linarith) h3
      have p4 : det3 a b x * det3 m e a < 0 := mul_neg_of_neg_of_pos hx hmea
      linarith
    refine ⟨?_, heax, sa⟩
    rw [det3_swap12]; linarith
  -- case analysis on the signs of the rays
  rcases lt_or_gt_of_ne na with sa | sa
  · -- `x` right of `m → a`
    rcases lt_or_gt_of_ne ne with se | se
    · rcases lt_or_gt_of_ne nd with sd | sd
      · -- `a, d, e` all negative: the relation forces `c` positive
        have sc : 0 < det3 m c x := by
          have p1 : det3 m c d * det3 m a x < 0 := mul_neg_of_pos_of_neg hmcd sa
          have p3 : det3 m a c * det3 m d x < 0 := mul_neg_of_pos_of_neg hmac sd
          exact pos_of_mul_pos_pos hmda (by linarith)
        exact Or.inr (Or.inr (Or.inl (Wcd sc sd)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Wde sd se))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Wea se sa))))
  · rcases lt_or_gt_of_ne nb with sb | sb
    · exact Or.inl (Wab sa sb)
    · rcases lt_or_gt_of_ne nc with sc | sc
      · exact Or.inr (Or.inl (Wbc sb sc))
      · have sd : det3 m d x < 0 := by
          have p1 : 0 < det3 m c d * det3 m a x := mul_pos hmcd sa
          have p2 : 0 < det3 m d a * det3 m c x := mul_pos hmda sc
          exact neg_of_mul_neg_pos hmac (by linarith)
        exact Or.inr (Or.inr (Or.inl (Wcd sc sd)))

/-- Harborth's final paragraph: one point in each of `B_2, B_1, B_0, B_4` (`B_3` empty) gives
the hole `Q_0 Q_1 b a Q_4` or its mirror. -/
theorem hole_of_one_each (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    {q0 q1 q2 q4 : ℝ²} (h0 : q0 ∈ P) (h1 : q1 ∈ P) (h2 : q2 ∈ P) (h4 : q4 ∈ P)
    (hq0 : InB e a b c m q0) (hq1 : InB a b c d m q1) (hq2 : InB b c d e m q2)
    (hq4 : InB d e a b m q4)
    (hone : ∀ x ∈ P, (InA a b m x → x = q0) ∧ (InA b c m x → x = q1) ∧ (InA c d m x → x = q2) ∧
      (InA e a m x → x = q4) ∧ ¬ InA d e m x) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  have hq0P : q0 ∈ (P : Set ℝ²) := Finset.mem_coe.mpr h0
  have hq1P : q1 ∈ (P : Set ℝ²) := Finset.mem_coe.mpr h1
  have hq2P : q2 ∈ (P : Set ℝ²) := Finset.mem_coe.mpr h2
  have hq4P : q4 ∈ (P : Set ℝ²) := Finset.mem_coe.mpr h4
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := id h
  obtain ⟨i1, i2, i3, i4, i5⟩ := id hin
  obtain ⟨g1, g2, g3, g4, g5⟩ := id hG
  obtain ⟨⟨q0_1, q0_2, q0_3⟩, q0_4, q0_5⟩ := hq0
  obtain ⟨⟨q1_1, q1_2, q1_3⟩, q1_4, q1_5⟩ := hq1
  obtain ⟨⟨q2_1, q2_2, q2_3⟩, q2_4, q2_5⟩ := hq2
  obtain ⟨⟨q4_1, q4_2, q4_3⟩, q4_4, q4_5⟩ := hq4
  -- sign facts that hold in every configuration (Grassmann–Plücker chasing)
  have uf1 : det3 a c q0 < 0 := by
    have g := det3_gp a b c m q0
    have up2 : det3 a b c * det3 a m q0 < 0 := mul_neg_of_pos_of_neg h1 q0_1
    have up3 : det3 a b q0 * det3 a c m < 0 := mul_neg_of_neg_of_pos q0_2 g1
    exact neg_of_mul_neg_pos i1 (by linarith only [g, up2, up3] : det3 a b m * det3 a c q0 < 0)
  have uf4 : 0 < det3 c a q1 := by
    have g := det3_gp c a b m q1
    have ur5 : det3 c b m < 0 := by
      have ee : det3 c b m = -det3 b c m := by unfold det3; ring
      linarith only [ee, i2]
    have ur6 : 0 < det3 c a b := by
      have ee : det3 c a b = det3 a b c := by unfold det3; ring
      linarith only [ee, h1]
    have ur7 : 0 < det3 c m q1 := by
      have ee : det3 c m q1 = -det3 m c q1 := by unfold det3; ring
      linarith only [ee, q1_3]
    have up8 : 0 < det3 c a b * det3 c m q1 := mul_pos ur6 ur7
    have ur9 : det3 c a m < 0 := by
      have ee : det3 c a m = -det3 a c m := by unfold det3; ring
      linarith only [ee, g1]
    have ur10 : 0 < det3 c b q1 := by
      have ee : det3 c b q1 = -det3 b c q1 := by unfold det3; ring
      linarith only [ee, q1_2]
    have up11 : det3 c a m * det3 c b q1 < 0 := mul_neg_of_neg_of_pos ur9 ur10
    exact pos_of_mul_neg_neg' ur5 (by linarith only [g, up8, up11] : det3 c a q1 * det3 c b m < 0)
  have uf12 : 0 < det3 d a q1 := by
    have g := det3_add a c d q1
    have ur13 : det3 a c q1 < 0 := by
      have ee : det3 a c q1 = -det3 c a q1 := by unfold det3; ring
      linarith only [ee, uf4]
    linarith only [g, ur13, q1_5, h4]
  have uf14 : 0 < det3 a d q4 := by
    have g := det3_gp a b d m q4
    have ur15 : 0 < det3 a m q4 := by
      have ee : det3 a m q4 = -det3 m a q4 := by unfold det3; ring
      linarith only [ee, q4_3]
    have up16 : 0 < det3 a b d * det3 a m q4 := mul_pos h2 ur15
    have ur17 : det3 a d m < 0 := by
      have ee : det3 a d m = -det3 d a m := by unfold det3; ring
      linarith only [ee, g4]
    have up18 : 0 < det3 a b q4 * det3 a d m := mul_pos_of_neg_of_neg q4_5 ur17
    exact pos_of_mul_pos_pos i1 (by linarith only [g, up16, up18] : 0 < det3 a b m * det3 a d q4)
  have uf19 : det3 a m q1 < 0 := by
    have g := det3_gp a b d m q1
    have ur20 : det3 a d q1 < 0 := by
      have ee : det3 a d q1 = -det3 d a q1 := by unfold det3; ring
      linarith only [ee, uf12]
    have up21 : det3 a b m * det3 a d q1 < 0 := mul_neg_of_pos_of_neg i1 ur20
    have ur22 : det3 a d m < 0 := by
      have ee : det3 a d m = -det3 d a m := by unfold det3; ring
      linarith only [ee, g4]
    have up23 : 0 < det3 a b q1 * det3 a d m := mul_pos_of_neg_of_neg q1_4 ur22
    exact neg_of_mul_neg_pos h2 (by linarith only [g, up21, up23] : det3 a b d * det3 a m q1 < 0)
  have uf24 : det3 a q0 q4 < 0 := by
    have g := det3_gp a b m q0 q4
    have ur25 : 0 < det3 a m q4 := by
      have ee : det3 a m q4 = -det3 m a q4 := by unfold det3; ring
      linarith only [ee, q4_3]
    have up26 : det3 a b q0 * det3 a m q4 < 0 := mul_neg_of_neg_of_pos q0_2 ur25
    have up27 : 0 < det3 a b q4 * det3 a m q0 := mul_pos_of_neg_of_neg q4_5 q0_1
    exact neg_of_mul_neg_pos i1 (by linarith only [g, up26, up27] : det3 a b m * det3 a q0 q4 < 0)
  have uf28 : det3 a q1 q4 < 0 := by
    have g := det3_gp a b d q1 q4
    have up29 : det3 a b q1 * det3 a d q4 < 0 := mul_neg_of_neg_of_pos q1_4 uf14
    have ur30 : det3 a d q1 < 0 := by
      have ee : det3 a d q1 = -det3 d a q1 := by unfold det3; ring
      linarith only [ee, uf12]
    have up31 : 0 < det3 a b q4 * det3 a d q1 := mul_pos_of_neg_of_neg q4_5 ur30
    exact neg_of_mul_neg_pos h2 (by linarith only [g, up29, up31] : det3 a b d * det3 a q1 q4 < 0)
  have uf32 : det3 b d q1 < 0 := by
    have g := det3_gp b a d m q1
    have ur33 : det3 b a m < 0 := by
      have ee : det3 b a m = -det3 a b m := by unfold det3; ring
      linarith only [ee, i1]
    have ur34 : det3 b a d < 0 := by
      have ee : det3 b a d = -det3 a b d := by unfold det3; ring
      linarith only [ee, h2]
    have up35 : 0 < det3 b a d * det3 b m q1 := mul_pos_of_neg_of_neg ur34 q1_1
    have ur36 : 0 < det3 b a q1 := by
      have ee : det3 b a q1 = -det3 a b q1 := by unfold det3; ring
      linarith only [ee, q1_4]
    have up37 : 0 < det3 b a q1 * det3 b d m := mul_pos ur36 g2
    exact neg_of_mul_pos_neg ur33 (by linarith only [g, up35, up37] : 0 < det3 b a m * det3 b d q1)
  have uf38 : 0 < det3 d b q2 := by
    have g := det3_gp d b c m q2
    have ur39 : det3 d c m < 0 := by
      have ee : det3 d c m = -det3 c d m := by unfold det3; ring
      linarith only [ee, i3]
    have ur40 : 0 < det3 d b c := by
      have ee : det3 d b c = det3 b c d := by unfold det3; ring
      linarith only [ee, h7]
    have ur41 : 0 < det3 d m q2 := by
      have ee : det3 d m q2 = -det3 m d q2 := by unfold det3; ring
      linarith only [ee, q2_3]
    have up42 : 0 < det3 d b c * det3 d m q2 := mul_pos ur40 ur41
    have ur43 : det3 d b m < 0 := by
      have ee : det3 d b m = -det3 b d m := by unfold det3; ring
      linarith only [ee, g2]
    have ur44 : 0 < det3 d c q2 := by
      have ee : det3 d c q2 = -det3 c d q2 := by unfold det3; ring
      linarith only [ee, q2_2]
    have up45 : det3 d b m * det3 d c q2 < 0 := mul_neg_of_neg_of_pos ur43 ur44
    exact pos_of_mul_neg_neg' ur39 (by linarith only [g, up42, up45] : det3 d b q2 * det3 d c m < 0)
  have uf46 : 0 < det3 b d q4 := by
    have g := det3_add a b d q4
    have ur47 : det3 d a q4 < 0 := by
      have ee : det3 d a q4 = -det3 a d q4 := by unfold det3; ring
      linarith only [ee, uf14]
    linarith only [g, q4_5, ur47, h2]
  have uf48 : 0 < det3 b e q0 := by
    have g := det3_gp b a e m q0
    have ur49 : det3 b a m < 0 := by
      have ee : det3 b a m = -det3 a b m := by unfold det3; ring
      linarith only [ee, i1]
    have ur50 : det3 b a e < 0 := by
      have ee : det3 b a e = -det3 a b e := by unfold det3; ring
      linarith only [ee, h3]
    have ur51 : 0 < det3 b m q0 := by
      have ee : det3 b m q0 = -det3 m b q0 := by unfold det3; ring
      linarith only [ee, q0_3]
    have up52 : det3 b a e * det3 b m q0 < 0 := mul_neg_of_neg_of_pos ur50 ur51
    have ur53 : 0 < det3 b a q0 := by
      have ee : det3 b a q0 = -det3 a b q0 := by unfold det3; ring
      linarith only [ee, q0_2]
    have ur54 : det3 b e m < 0 := by
      have ee : det3 b e m = -det3 e b m := by unfold det3; ring
      linarith only [ee, g5]
    have up55 : det3 b a q0 * det3 b e m < 0 := mul_neg_of_pos_of_neg ur53 ur54
    exact pos_of_mul_neg_neg ur49 (by linarith only [g, up52, up55] : det3 b a m * det3 b e q0 < 0)
  have uf56 : 0 < det3 e b q2 := by
    have g := det3_add b d e q2
    have ur57 : det3 b d q2 < 0 := by
      have ee : det3 b d q2 = -det3 d b q2 := by unfold det3; ring
      linarith only [ee, uf38]
    linarith only [g, ur57, q2_5, h9]
  have uf64 : det3 b m q2 < 0 := by
    have g := det3_gp b c e m q2
    have ur65 : det3 b e q2 < 0 := by
      have ee : det3 b e q2 = -det3 e b q2 := by unfold det3; ring
      linarith only [ee, uf56]
    have up66 : det3 b c m * det3 b e q2 < 0 := mul_neg_of_pos_of_neg i2 ur65
    have ur67 : det3 b e m < 0 := by
      have ee : det3 b e m = -det3 e b m := by unfold det3; ring
      linarith only [ee, g5]
    have up68 : 0 < det3 b c q2 * det3 b e m := mul_pos_of_neg_of_neg q2_4 ur67
    exact neg_of_mul_neg_pos h8 (by linarith only [g, up66, up68] : det3 b c e * det3 b m q2 < 0)
  have uf69 : 0 < det3 b m q4 := by
    have g := det3_gp b a d m q4
    have ur70 : det3 b a d < 0 := by
      have ee : det3 b a d = -det3 a b d := by unfold det3; ring
      linarith only [ee, h2]
    have ur71 : det3 b a m < 0 := by
      have ee : det3 b a m = -det3 a b m := by unfold det3; ring
      linarith only [ee, i1]
    have up72 : det3 b a m * det3 b d q4 < 0 := mul_neg_of_neg_of_pos ur71 uf46
    have ur73 : 0 < det3 b a q4 := by
      have ee : det3 b a q4 = -det3 a b q4 := by unfold det3; ring
      linarith only [ee, q4_5]
    have up74 : 0 < det3 b a q4 * det3 b d m := mul_pos ur73 g2
    exact pos_of_mul_neg_neg ur70 (by linarith only [g, up72, up74] : det3 b a d * det3 b m q4 < 0)
  have uf75 : 0 < det3 b q0 q1 := by
    have g := det3_gp b a m q0 q1
    have ur76 : det3 b a m < 0 := by
      have ee : det3 b a m = -det3 a b m := by unfold det3; ring
      linarith only [ee, i1]
    have ur77 : 0 < det3 b a q0 := by
      have ee : det3 b a q0 = -det3 a b q0 := by unfold det3; ring
      linarith only [ee, q0_2]
    have up78 : det3 b a q0 * det3 b m q1 < 0 := mul_neg_of_pos_of_neg ur77 q1_1
    have ur79 : 0 < det3 b a q1 := by
      have ee : det3 b a q1 = -det3 a b q1 := by unfold det3; ring
      linarith only [ee, q1_4]
    have ur80 : 0 < det3 b m q0 := by
      have ee : det3 b m q0 = -det3 m b q0 := by unfold det3; ring
      linarith only [ee, q0_3]
    have up81 : 0 < det3 b a q1 * det3 b m q0 := mul_pos ur79 ur80
    exact pos_of_mul_neg_neg ur76 (by linarith only [g, up78, up81] : det3 b a m * det3 b q0 q1 < 0)
  have uf82 : 0 < det3 b q0 q2 := by
    have g := det3_gp b c e q0 q2
    have ur83 : det3 b e q2 < 0 := by
      have ee : det3 b e q2 = -det3 e b q2 := by unfold det3; ring
      linarith only [ee, uf56]
    have up84 : 0 < det3 b c q0 * det3 b e q2 := mul_pos_of_neg_of_neg q0_5 ur83
    have up85 : det3 b c q2 * det3 b e q0 < 0 := mul_neg_of_neg_of_pos q2_4 uf48
    exact pos_of_mul_pos_pos h8 (by linarith only [g, up84, up85] : 0 < det3 b c e * det3 b q0 q2)
  have uf86 : det3 b q1 q4 < 0 := by
    have g := det3_gp b a d q1 q4
    have ur87 : det3 b a d < 0 := by
      have ee : det3 b a d = -det3 a b d := by unfold det3; ring
      linarith only [ee, h2]
    have ur88 : 0 < det3 b a q1 := by
      have ee : det3 b a q1 = -det3 a b q1 := by unfold det3; ring
      linarith only [ee, q1_4]
    have up89 : 0 < det3 b a q1 * det3 b d q4 := mul_pos ur88 uf46
    have ur90 : 0 < det3 b a q4 := by
      have ee : det3 b a q4 = -det3 a b q4 := by unfold det3; ring
      linarith only [ee, q4_5]
    have up91 : det3 b a q4 * det3 b d q1 < 0 := mul_neg_of_pos_of_neg ur90 uf32
    exact neg_of_mul_pos_neg ur87 (by linarith only [g, up89, up91] : 0 < det3 b a d * det3 b q1 q4)
  have uf92 : 0 < det3 c e q0 := by
    have g := det3_add a c e q0
    linarith only [g, uf1, q0_4, h5]
  have uf93 : det3 c e q2 < 0 := by
    have g := det3_gp c b e m q2
    have ur94 : det3 c b m < 0 := by
      have ee : det3 c b m = -det3 b c m := by unfold det3; ring
      linarith only [ee, i2]
    have ur95 : det3 c b e < 0 := by
      have ee : det3 c b e = -det3 b c e := by unfold det3; ring
      linarith only [ee, h8]
    have up96 : 0 < det3 c b e * det3 c m q2 := mul_pos_of_neg_of_neg ur95 q2_1
    have ur97 : 0 < det3 c b q2 := by
      have ee : det3 c b q2 = -det3 b c q2 := by unfold det3; ring
      linarith only [ee, q2_4]
    have up98 : 0 < det3 c b q2 * det3 c e m := mul_pos ur97 g3
    exact neg_of_mul_pos_neg ur94 (by linarith only [g, up96, up98] : 0 < det3 c b m * det3 c e q2)
  have uf105 : 0 < det3 c q0 q2 := by
    have g := det3_gp c b e q0 q2
    have ur106 : det3 c b e < 0 := by
      have ee : det3 c b e = -det3 b c e := by unfold det3; ring
      linarith only [ee, h8]
    have ur107 : 0 < det3 c b q0 := by
      have ee : det3 c b q0 = -det3 b c q0 := by unfold det3; ring
      linarith only [ee, q0_5]
    have up108 : det3 c b q0 * det3 c e q2 < 0 := mul_neg_of_pos_of_neg ur107 uf93
    have ur109 : 0 < det3 c b q2 := by
      have ee : det3 c b q2 = -det3 b c q2 := by unfold det3; ring
      linarith only [ee, q2_4]
    have up110 : 0 < det3 c b q2 * det3 c e q0 := mul_pos ur109 uf92
    exact pos_of_mul_neg_neg ur106 (by linarith only [g, up108, up110] : det3 c b e * det3 c q0 q2 < 0)
  have uf111 : 0 < det3 c q1 q2 := by
    have g := det3_gp c b m q1 q2
    have ur112 : det3 c b m < 0 := by
      have ee : det3 c b m = -det3 b c m := by unfold det3; ring
      linarith only [ee, i2]
    have ur113 : 0 < det3 c b q1 := by
      have ee : det3 c b q1 = -det3 b c q1 := by unfold det3; ring
      linarith only [ee, q1_2]
    have up114 : det3 c b q1 * det3 c m q2 < 0 := mul_neg_of_pos_of_neg ur113 q2_1
    have ur115 : 0 < det3 c b q2 := by
      have ee : det3 c b q2 = -det3 b c q2 := by unfold det3; ring
      linarith only [ee, q2_4]
    have ur116 : 0 < det3 c m q1 := by
      have ee : det3 c m q1 = -det3 m c q1 := by unfold det3; ring
      linarith only [ee, q1_3]
    have up117 : 0 < det3 c b q2 * det3 c m q1 := mul_pos ur115 ur116
    exact pos_of_mul_neg_neg ur112 (by linarith only [g, up114, up117] : det3 c b m * det3 c q1 q2 < 0)
  have uf118 : 0 < det3 d m q1 := by
    have g := det3_gp d a b m q1
    have ur119 : 0 < det3 d a b := by
      have ee : det3 d a b = det3 a b d := by unfold det3; ring
      linarith only [ee, h2]
    have ur120 : 0 < det3 d b q1 := by
      have ee : det3 d b q1 = -det3 b d q1 := by unfold det3; ring
      linarith only [ee, uf32]
    have up121 : 0 < det3 d a m * det3 d b q1 := mul_pos g4 ur120
    have ur122 : det3 d b m < 0 := by
      have ee : det3 d b m = -det3 b d m := by unfold det3; ring
      linarith only [ee, g2]
    have up123 : det3 d a q1 * det3 d b m < 0 := mul_neg_of_pos_of_neg uf12 ur122
    exact pos_of_mul_pos_pos ur119 (by linarith only [g, up121, up123] : 0 < det3 d a b * det3 d m q1)
  have uf124 : det3 d m q4 < 0 := by
    have g := det3_gp d a b m q4
    have ur125 : 0 < det3 d a b := by
      have ee : det3 d a b = det3 a b d := by unfold det3; ring
      linarith only [ee, h2]
    have ur126 : det3 d b q4 < 0 := by
      have ee : det3 d b q4 = -det3 b d q4 := by unfold det3; ring
      linarith only [ee, uf46]
    have up127 : det3 d a m * det3 d b q4 < 0 := mul_neg_of_pos_of_neg g4 ur126
    have ur128 : det3 d a q4 < 0 := by
      have ee : det3 d a q4 = -det3 a d q4 := by unfold det3; ring
      linarith only [ee, uf14]
    have ur129 : det3 d b m < 0 := by
      have ee : det3 d b m = -det3 b d m := by unfold det3; ring
      linarith only [ee, g2]
    have up130 : 0 < det3 d a q4 * det3 d b m := mul_pos_of_neg_of_neg ur128 ur129
    exact neg_of_mul_neg_pos ur125 (by linarith only [g, up127, up130] : det3 d a b * det3 d m q4 < 0)
  have uf131 : det3 d q1 q4 < 0 := by
    have g := det3_add a d q1 q4
    have ur132 : 0 < det3 q1 a q4 := by
      have ee : det3 q1 a q4 = -det3 a q1 q4 := by unfold det3; ring
      linarith only [ee, uf28]
    have ur133 : det3 a d q1 < 0 := by
      have ee : det3 a d q1 = -det3 d a q1 := by unfold det3; ring
      linarith only [ee, uf12]
    linarith only [g, uf14, ur132, ur133]
  have uf134 : 0 < det3 d q2 q4 := by
    have g := det3_gp d b e q2 q4
    have ur135 : det3 d b e < 0 := by
      have ee : det3 d b e = -det3 b d e := by unfold det3; ring
      linarith only [ee, h9]
    have up136 : det3 d b q2 * det3 d e q4 < 0 := mul_neg_of_pos_of_neg uf38 q4_4
    have ur137 : det3 d b q4 < 0 := by
      have ee : det3 d b q4 = -det3 b d q4 := by unfold det3; ring
      linarith only [ee, uf46]
    have up138 : 0 < det3 d b q4 * det3 d e q2 := mul_pos_of_neg_of_neg ur137 q2_5
    exact pos_of_mul_neg_neg ur135 (by linarith only [g, up136, up138] : det3 d b e * det3 d q2 q4 < 0)
  have uf139 : det3 e m q0 < 0 := by
    have g := det3_gp e a c m q0
    have ur140 : 0 < det3 e a c := by
      have ee : det3 e a c = det3 a c e := by unfold det3; ring
      linarith only [ee, h5]
    have ur141 : det3 e c q0 < 0 := by
      have ee : det3 e c q0 = -det3 c e q0 := by unfold det3; ring
      linarith only [ee, uf92]
    have up142 : det3 e a m * det3 e c q0 < 0 := mul_neg_of_pos_of_neg i5 ur141
    have ur143 : det3 e c m < 0 := by
      have ee : det3 e c m = -det3 c e m := by unfold det3; ring
      linarith only [ee, g3]
    have up144 : 0 < det3 e a q0 * det3 e c m := mul_pos_of_neg_of_neg q0_4 ur143
    exact neg_of_mul_neg_pos ur140 (by linarith only [g, up142, up144] : det3 e a c * det3 e m q0 < 0)
  have uf151 : 0 < det3 e q0 q2 := by
    have g := det3_add b e q0 q2
    have ur152 : det3 b e q2 < 0 := by
      have ee : det3 b e q2 = -det3 e b q2 := by unfold det3; ring
      linarith only [ee, uf56]
    have ur153 : det3 q0 b q2 < 0 := by
      have ee : det3 q0 b q2 = -det3 b q0 q2 := by unfold det3; ring
      linarith only [ee, uf82]
    linarith only [g, ur152, ur153, uf48]
  have uf176 : det3 q0 m q2 < 0 := by
    have g := det3_gp q0 b e m q2
    have ur177 : 0 < det3 q0 b e := by
      have ee : det3 q0 b e = det3 b e q0 := by unfold det3; ring
      linarith only [ee, uf48]
    have ur178 : 0 < det3 q0 b m := by
      have ee : det3 q0 b m = -det3 m b q0 := by unfold det3; ring
      linarith only [ee, q0_3]
    have ur179 : det3 q0 e q2 < 0 := by
      have ee : det3 q0 e q2 = -det3 e q0 q2 := by unfold det3; ring
      linarith only [ee, uf151]
    have up180 : det3 q0 b m * det3 q0 e q2 < 0 := mul_neg_of_pos_of_neg ur178 ur179
    have ur181 : det3 q0 b q2 < 0 := by
      have ee : det3 q0 b q2 = -det3 b q0 q2 := by unfold det3; ring
      linarith only [ee, uf82]
    have ur182 : det3 q0 e m < 0 := by
      have ee : det3 q0 e m = det3 e m q0 := by unfold det3; ring
      linarith only [ee, uf139]
    have up183 : 0 < det3 q0 b q2 * det3 q0 e m := mul_pos_of_neg_of_neg ur181 ur182
    exact neg_of_mul_neg_pos ur177 (by linarith only [g, up180, up183] : det3 q0 b e * det3 q0 m q2 < 0)
  have uf184 : det3 m q0 q4 < 0 := by
    have g := det3_gp m a b q0 q4
    have ur185 : 0 < det3 m a b := by
      have ee : det3 m a b = det3 a b m := by unfold det3; ring
      linarith only [ee, i1]
    have ur186 : 0 < det3 m a q0 := by
      have ee : det3 m a q0 = -det3 a m q0 := by unfold det3; ring
      linarith only [ee, q0_1]
    have ur187 : det3 m b q4 < 0 := by
      have ee : det3 m b q4 = -det3 b m q4 := by unfold det3; ring
      linarith only [ee, uf69]
    have up188 : det3 m a q0 * det3 m b q4 < 0 := mul_neg_of_pos_of_neg ur186 ur187
    have up189 : 0 < det3 m a q4 * det3 m b q0 := mul_pos_of_neg_of_neg q4_3 q0_3
    exact neg_of_mul_neg_pos ur185 (by linarith only [g, up188, up189] : det3 m a b * det3 m q0 q4 < 0)
  have uf190 : 0 < det3 m q1 q2 := by
    have g := det3_gp m b c q1 q2
    have ur191 : 0 < det3 m b c := by
      have ee : det3 m b c = det3 b c m := by unfold det3; ring
      linarith only [ee, i2]
    have ur192 : 0 < det3 m b q1 := by
      have ee : det3 m b q1 = -det3 b m q1 := by unfold det3; ring
      linarith only [ee, q1_1]
    have ur193 : 0 < det3 m c q2 := by
      have ee : det3 m c q2 = -det3 c m q2 := by unfold det3; ring
      linarith only [ee, q2_1]
    have up194 : 0 < det3 m b q1 * det3 m c q2 := mul_pos ur192 ur193
    have ur195 : 0 < det3 m b q2 := by
      have ee : det3 m b q2 = -det3 b m q2 := by unfold det3; ring
      linarith only [ee, uf64]
    have up196 : det3 m b q2 * det3 m c q1 < 0 := mul_neg_of_pos_of_neg ur195 q1_3
    exact pos_of_mul_pos_pos ur191 (by linarith only [g, up194, up196] : 0 < det3 m b c * det3 m q1 q2)
  have uf197 : 0 < det3 q1 m q4 := by
    have g := det3_gp q1 a d m q4
    have ur198 : det3 q1 a d < 0 := by
      have ee : det3 q1 a d = -det3 d a q1 := by unfold det3; ring
      linarith only [ee, uf12]
    have ur199 : det3 q1 a m < 0 := by
      have ee : det3 q1 a m = det3 a m q1 := by unfold det3; ring
      linarith only [ee, uf19]
    have ur200 : 0 < det3 q1 d q4 := by
      have ee : det3 q1 d q4 = -det3 d q1 q4 := by unfold det3; ring
      linarith only [ee, uf131]
    have up201 : det3 q1 a m * det3 q1 d q4 < 0 := mul_neg_of_neg_of_pos ur199 ur200
    have ur202 : 0 < det3 q1 a q4 := by
      have ee : det3 q1 a q4 = -det3 a q1 q4 := by unfold det3; ring
      linarith only [ee, uf28]
    have ur203 : 0 < det3 q1 d m := by
      have ee : det3 q1 d m = det3 d m q1 := by unfold det3; ring
      linarith only [ee, uf118]
    have up204 : 0 < det3 q1 a q4 * det3 q1 d m := mul_pos ur202 ur203
    exact pos_of_mul_neg_neg ur198 (by linarith only [g, up201, up204] : det3 q1 a d * det3 q1 m q4 < 0)
  have uf205 : 0 < det3 m q2 q4 := by
    have g := det3_add d m q2 q4
    have ur206 : det3 q2 d q4 < 0 := by
      have ee : det3 q2 d q4 = -det3 d q2 q4 := by unfold det3; ring
      linarith only [ee, uf134]
    have ur207 : 0 < det3 d m q2 := by
      have ee : det3 d m q2 = -det3 m d q2 := by unfold det3; ring
      linarith only [ee, q2_3]
    linarith only [g, uf124, ur206, ur207]
  have uf208 : 0 < det3 q0 q2 q4 := by
    have g := det3_add m q0 q2 q4
    have ur209 : det3 q2 m q4 < 0 := by
      have ee : det3 q2 m q4 = -det3 m q2 q4 := by unfold det3; ring
      linarith only [ee, uf205]
    have ur210 : 0 < det3 m q0 q2 := by
      have ee : det3 m q0 q2 = -det3 q0 m q2 := by unfold det3; ring
      linarith only [ee, uf176]
    linarith only [g, uf184, ur209, ur210]
  have uf211 : 0 < det3 q1 q2 q4 := by
    have g := det3_add m q1 q2 q4
    have ur212 : det3 m q1 q4 < 0 := by
      have ee : det3 m q1 q4 = -det3 q1 m q4 := by unfold det3; ring
      linarith only [ee, uf197]
    have ur213 : det3 q2 m q4 < 0 := by
      have ee : det3 q2 m q4 = -det3 m q2 q4 := by unfold det3; ring
      linarith only [ee, uf205]
    linarith only [g, ur212, ur213, uf190]
  have uf219 : det3 q0 a q2 < 0 := by
    have g := det3_gp q0 a b e q2
    have ur220 : 0 < det3 q0 b e := by
      have ee : det3 q0 b e = det3 b e q0 := by unfold det3; ring
      linarith only [ee, uf48]
    have ur221 : det3 q0 a b < 0 := by
      have ee : det3 q0 a b = det3 a b q0 := by unfold det3; ring
      linarith only [ee, q0_2]
    have ur222 : det3 q0 e q2 < 0 := by
      have ee : det3 q0 e q2 = -det3 e q0 q2 := by unfold det3; ring
      linarith only [ee, uf151]
    have up223 : 0 < det3 q0 a b * det3 q0 e q2 := mul_pos_of_neg_of_neg ur221 ur222
    have ur224 : 0 < det3 q0 a e := by
      have ee : det3 q0 a e = -det3 e a q0 := by unfold det3; ring
      linarith only [ee, q0_4]
    have ur225 : det3 q0 b q2 < 0 := by
      have ee : det3 q0 b q2 = -det3 b q0 q2 := by unfold det3; ring
      linarith only [ee, uf82]
    have up226 : det3 q0 a e * det3 q0 b q2 < 0 := mul_neg_of_pos_of_neg ur224 ur225
    exact neg_of_mul_neg_pos' ur220 (by linarith only [g, up223, up226] : det3 q0 a q2 * det3 q0 b e < 0)
  have uf227 : det3 q1 a q2 < 0 := by
    have g := det3_gp q1 a m q2 q4
    have ur228 : det3 q1 a m < 0 := by
      have ee : det3 q1 a m = det3 a m q1 := by unfold det3; ring
      linarith only [ee, uf19]
    have up229 : det3 q1 a m * det3 q1 q2 q4 < 0 := mul_neg_of_neg_of_pos ur228 uf211
    have ur230 : 0 < det3 q1 a q4 := by
      have ee : det3 q1 a q4 = -det3 a q1 q4 := by unfold det3; ring
      linarith only [ee, uf28]
    have ur231 : det3 q1 m q2 < 0 := by
      have ee : det3 q1 m q2 = -det3 m q1 q2 := by unfold det3; ring
      linarith only [ee, uf190]
    have up232 : det3 q1 a q4 * det3 q1 m q2 < 0 := mul_neg_of_pos_of_neg ur230 ur231
    exact neg_of_mul_neg_pos' uf197 (by linarith only [g, up229, up232] : det3 q1 a q2 * det3 q1 m q4 < 0)
  have uf241 : 0 < det3 q0 b q4 := by
    have g := det3_gp q0 a b q2 q4
    have ur242 : det3 q0 a b < 0 := by
      have ee : det3 q0 a b = det3 a b q0 := by unfold det3; ring
      linarith only [ee, q0_2]
    have up243 : det3 q0 a b * det3 q0 q2 q4 < 0 := mul_neg_of_neg_of_pos ur242 uf208
    have ur244 : 0 < det3 q0 a q4 := by
      have ee : det3 q0 a q4 = -det3 a q0 q4 := by unfold det3; ring
      linarith only [ee, uf24]
    have ur245 : det3 q0 b q2 < 0 := by
      have ee : det3 q0 b q2 = -det3 b q0 q2 := by unfold det3; ring
      linarith only [ee, uf82]
    have up246 : det3 q0 a q4 * det3 q0 b q2 < 0 := mul_neg_of_pos_of_neg ur244 ur245
    exact pos_of_mul_neg_neg uf219 (by linarith only [g, up243, up246] : det3 q0 a q2 * det3 q0 b q4 < 0)
  have uf247 : det3 q1 b q2 < 0 := by
    have g := det3_gp q1 a b c q2
    have ur248 : det3 q1 a c < 0 := by
      have ee : det3 q1 a c = -det3 c a q1 := by unfold det3; ring
      linarith only [ee, uf4]
    have ur249 : det3 q1 a b < 0 := by
      have ee : det3 q1 a b = det3 a b q1 := by unfold det3; ring
      linarith only [ee, q1_4]
    have ur250 : det3 q1 c q2 < 0 := by
      have ee : det3 q1 c q2 = -det3 c q1 q2 := by unfold det3; ring
      linarith only [ee, uf111]
    have up251 : 0 < det3 q1 a b * det3 q1 c q2 := mul_pos_of_neg_of_neg ur249 ur250
    have ur252 : det3 q1 b c < 0 := by
      have ee : det3 q1 b c = det3 b c q1 := by unfold det3; ring
      linarith only [ee, q1_2]
    have up253 : 0 < det3 q1 a q2 * det3 q1 b c := mul_pos_of_neg_of_neg uf227 ur252
    exact neg_of_mul_pos_neg ur248 (by linarith only [g, up251, up253] : 0 < det3 q1 a c * det3 q1 b q2)
  have umbq4 : det3 m b q4 < 0 := by
    have ee : det3 m b q4 = -det3 b m q4 := by unfold det3; ring
    linarith only [ee, uf69]
  have ubmq2 : det3 b m q2 < 0 := uf64
  -- `m` is distinct from the vertices
  have hma : m ≠ a := by intro hh; rw [hh] at i5; simp at i5
  have hmb : m ≠ b := by intro hh; rw [hh] at i1; simp at i1
  have hmc : m ≠ c := by intro hh; rw [hh] at i3; simp at i3
  have hmd : m ≠ d := by intro hh; rw [hh] at i3; simp at i3
  have hme : m ≠ e := by intro hh; rw [hh] at i4; simp at i4
  -- `q0, q1, q4` are distinct, so `det3 q0 q1 q4 ≠ 0`
  have mbq1 : 0 < det3 m b q1 := by
    have ee : det3 m b q1 = -det3 b m q1 := by unfold det3; ring
    linarith only [ee, q1_1]
  have amq4 : 0 < det3 a m q4 := by
    have ee : det3 a m q4 = -det3 m a q4 := by unfold det3; ring
    linarith only [ee, q4_3]
  have hq01 : q0 ≠ q1 := by intro hh; rw [hh] at q0_3; linarith only [q0_3, mbq1]
  have hq14 : q1 ≠ q4 := by intro hh; rw [hh] at mbq1; linarith only [mbq1, umbq4]
  have hq04 : q0 ≠ q4 := by intro hh; rw [hh] at q0_1; linarith only [q0_1, amq4]
  have hs : det3 q0 q1 q4 ≠ 0 :=
    det3_ne_zero_of_nt hnt (hq0P) (hq1P) (hq4P)
      hq01 hq14 hq04
  rcases lt_or_gt_of_ne hs with s | s
  · -- `q4` is right of `q0 → q1`: the hole is `q0 q1 q2 c b` (the mirror case)
    have uf268 : 0 < det3 q0 c q4 := by
      have g := det3_gp q0 a c q2 q4
      have ur269 : det3 q0 a c < 0 := by
        have ee : det3 q0 a c = det3 a c q0 := by unfold det3; ring
        linarith only [ee, uf1]
      have up270 : det3 q0 a c * det3 q0 q2 q4 < 0 := mul_neg_of_neg_of_pos ur269 uf208
      have ur271 : 0 < det3 q0 a q4 := by
        have ee : det3 q0 a q4 = -det3 a q0 q4 := by unfold det3; ring
        linarith only [ee, uf24]
      have ur272 : det3 q0 c q2 < 0 := by
        have ee : det3 q0 c q2 = -det3 c q0 q2 := by unfold det3; ring
        linarith only [ee, uf105]
      have up273 : det3 q0 a q4 * det3 q0 c q2 < 0 := mul_neg_of_pos_of_neg ur271 ur272
      exact pos_of_mul_neg_neg uf219 (by linarith only [g, up270, up273] : det3 q0 a q2 * det3 q0 c q4 < 0)
    have nf1 : det3 q0 c q1 < 0 := by
      have g := det3_gp q0 b c q1 q4
      have nr2 : det3 q0 b c < 0 := by
        have ee : det3 q0 b c = det3 b c q0 := by unfold det3; ring
        linarith only [ee, q0_5]
      have np3 : 0 < det3 q0 b c * det3 q0 q1 q4 := mul_pos_of_neg_of_neg nr2 s
      have nr4 : det3 q0 b q1 < 0 := by
        have ee : det3 q0 b q1 = -det3 b q0 q1 := by unfold det3; ring
        linarith only [ee, uf75]
      have np5 : det3 q0 b q1 * det3 q0 c q4 < 0 := mul_neg_of_neg_of_pos nr4 uf268
      exact neg_of_mul_neg_pos uf241 (by linarith only [g, np3, np5] : det3 q0 b q4 * det3 q0 c q1 < 0)
    have nf14 : 0 < det3 q0 q1 q2 := by
      have g := det3_gp q0 b q1 q2 q4
      have nr15 : det3 q0 b q1 < 0 := by
        have ee : det3 q0 b q1 = -det3 b q0 q1 := by unfold det3; ring
        linarith only [ee, uf75]
      have np16 : det3 q0 b q1 * det3 q0 q2 q4 < 0 := mul_neg_of_neg_of_pos nr15 uf208
      have nr17 : det3 q0 b q2 < 0 := by
        have ee : det3 q0 b q2 = -det3 b q0 q2 := by unfold det3; ring
        linarith only [ee, uf82]
      have np18 : 0 < det3 q0 b q2 * det3 q0 q1 q4 := mul_pos_of_neg_of_neg nr17 s
      exact pos_of_mul_pos_pos uf241 (by linarith only [g, np16, np18] : 0 < det3 q0 b q4 * det3 q0 q1 q2)
    have k2_0 : 0 < det3 q0 q1 q2 := nf14
    have k2_1 : 0 < det3 q0 q1 c := by
      have ee : det3 q0 q1 c = -det3 q0 c q1 := by unfold det3; ring
      linarith only [ee, nf1]
    have k2_2 : 0 < det3 q0 q1 b := by
      have ee : det3 q0 q1 b = det3 b q0 q1 := by unfold det3; ring
      linarith only [ee, uf75]
    have k2_3 : 0 < det3 q0 q2 c := by
      have ee : det3 q0 q2 c = det3 c q0 q2 := by unfold det3; ring
      linarith only [ee, uf105]
    have k2_4 : 0 < det3 q0 q2 b := by
      have ee : det3 q0 q2 b = det3 b q0 q2 := by unfold det3; ring
      linarith only [ee, uf82]
    have k2_5 : 0 < det3 q0 c b := by
      have ee : det3 q0 c b = -det3 b c q0 := by unfold det3; ring
      linarith only [ee, q0_5]
    have k2_6 : 0 < det3 q1 q2 c := by
      have ee : det3 q1 q2 c = det3 c q1 q2 := by unfold det3; ring
      linarith only [ee, uf111]
    have k2_7 : 0 < det3 q1 q2 b := by
      have ee : det3 q1 q2 b = -det3 q1 b q2 := by unfold det3; ring
      linarith only [ee, uf247]
    have k2_8 : 0 < det3 q1 c b := by
      have ee : det3 q1 c b = -det3 b c q1 := by unfold det3; ring
      linarith only [ee, q1_2]
    have k2_9 : 0 < det3 q2 c b := by
      have ee : det3 q2 c b = -det3 b c q2 := by unfold det3; ring
      linarith only [ee, q2_4]
    refine ⟨q0, q1, q2, c, b, hq0P, hq1P, hq2P,
      Finset.mem_coe.mpr hc, Finset.mem_coe.mpr hb,
      ⟨k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9⟩, ?_⟩
    intro x hx hxin
    obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
    have hbcx : det3 b c x < 0 := by
      have ee : det3 c b x = -det3 b c x := by unfold det3; ring
      linarith only [ee, j4]
    have hxa : x ≠ a := by
      intro hh; rw [hh] at hbcx
      have ee : det3 b c a = det3 a b c := by unfold det3; ring
      linarith only [ee, hbcx, h1]
    have hxb : x ≠ b := by intro hh; rw [hh] at hbcx; simp at hbcx
    have hxc : x ≠ c := by intro hh; rw [hh] at hbcx; simp at hbcx
    have hxd : x ≠ d := by intro hh; rw [hh] at hbcx; linarith only [hbcx, h7]
    have hxe : x ≠ e := by intro hh; rw [hh] at hbcx; linarith only [hbcx, h8]
    have hxm : x ≠ m := by intro hh; rw [hh] at hbcx; linarith only [hbcx, i2]
    have na : det3 m a x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr ha) hx hma hxa.symm hxm.symm
    have nb : det3 m b x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hb) hx hmb hxb.symm hxm.symm
    have nc : det3 m c x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hc) hx hmc hxc.symm hxm.symm
    have nd : det3 m d x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hd) hx hmd hxd.symm hxm.symm
    have ne : det3 m e x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr he) hx hme hxe.symm hxm.symm
    obtain ⟨o0, o1, o2, o4, o3⟩ := hone x (Finset.mem_coe.mp hx)
    rcases inA_of_beyond (conv5_rot h) (inside5_rot hin) (gconv_rot hG) hbcx nb nc nd ne na with
      A1 | A2 | A3 | A4 | A0
    · rw [o1 A1] at j2; simp at j2
    · rw [o2 A2] at j2; simp at j2
    · exact o3 A3
    · rw [o4 A4] at j1; linarith only [j1, s]
    · rw [o0 A0] at j1; simp at j1
  · -- `q4` is left of `q0 → q1`: the hole is `q0 q1 b a q4`
    have sf1 : det3 q0 a q1 < 0 := by
      have g := det3_gp q0 a b q1 q4
      have sr2 : det3 q0 a b < 0 := by
        have ee : det3 q0 a b = det3 a b q0 := by unfold det3; ring
        linarith only [ee, q0_2]
      have sp3 : det3 q0 a b * det3 q0 q1 q4 < 0 := mul_neg_of_neg_of_pos sr2 s
      have sr4 : 0 < det3 q0 a q4 := by
        have ee : det3 q0 a q4 = -det3 a q0 q4 := by unfold det3; ring
        linarith only [ee, uf24]
      have sr5 : det3 q0 b q1 < 0 := by
        have ee : det3 q0 b q1 = -det3 b q0 q1 := by unfold det3; ring
        linarith only [ee, uf75]
      have sp6 : det3 q0 a q4 * det3 q0 b q1 < 0 := mul_neg_of_pos_of_neg sr4 sr5
      exact neg_of_mul_neg_pos' uf241 (by linarith only [g, sp3, sp6] : det3 q0 a q1 * det3 q0 b q4 < 0)
    have k1_0 : 0 < det3 q0 q1 b := by
      have ee : det3 q0 q1 b = det3 b q0 q1 := by unfold det3; ring
      linarith only [ee, uf75]
    have k1_1 : 0 < det3 q0 q1 a := by
      have ee : det3 q0 q1 a = -det3 q0 a q1 := by unfold det3; ring
      linarith only [ee, sf1]
    have k1_2 : 0 < det3 q0 q1 q4 := s
    have k1_3 : 0 < det3 q0 b a := by
      have ee : det3 q0 b a = -det3 a b q0 := by unfold det3; ring
      linarith only [ee, q0_2]
    have k1_4 : 0 < det3 q0 b q4 := uf241
    have k1_5 : 0 < det3 q0 a q4 := by
      have ee : det3 q0 a q4 = -det3 a q0 q4 := by unfold det3; ring
      linarith only [ee, uf24]
    have k1_6 : 0 < det3 q1 b a := by
      have ee : det3 q1 b a = -det3 a b q1 := by unfold det3; ring
      linarith only [ee, q1_4]
    have k1_7 : 0 < det3 q1 b q4 := by
      have ee : det3 q1 b q4 = -det3 b q1 q4 := by unfold det3; ring
      linarith only [ee, uf86]
    have k1_8 : 0 < det3 q1 a q4 := by
      have ee : det3 q1 a q4 = -det3 a q1 q4 := by unfold det3; ring
      linarith only [ee, uf28]
    have k1_9 : 0 < det3 b a q4 := by
      have ee : det3 b a q4 = -det3 a b q4 := by unfold det3; ring
      linarith only [ee, q4_5]
    refine ⟨q0, q1, b, a, q4, hq0P, hq1P, Finset.mem_coe.mpr hb,
      Finset.mem_coe.mpr ha, hq4P,
      ⟨k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9⟩, ?_⟩
    intro x hx hxin
    obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
    have habx : det3 a b x < 0 := by
      have ee : det3 b a x = -det3 a b x := by unfold det3; ring
      linarith only [ee, j3]
    have hxa : x ≠ a := by intro hh; rw [hh] at habx; simp at habx
    have hxb : x ≠ b := by intro hh; rw [hh] at habx; simp at habx
    have hxc : x ≠ c := by intro hh; rw [hh] at habx; linarith only [habx, h1]
    have hxd : x ≠ d := by intro hh; rw [hh] at habx; linarith only [habx, h2]
    have hxe : x ≠ e := by intro hh; rw [hh] at habx; linarith only [habx, h3]
    have hxm : x ≠ m := by intro hh; rw [hh] at habx; linarith only [habx, i1]
    have na : det3 m a x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr ha) hx hma hxa.symm hxm.symm
    have nb : det3 m b x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hb) hx hmb hxb.symm hxm.symm
    have nc : det3 m c x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hc) hx hmc hxc.symm hxm.symm
    have nd : det3 m d x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hd) hx hmd hxd.symm hxm.symm
    have ne : det3 m e x ≠ 0 :=
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr he) hx hme hxe.symm hxm.symm
    obtain ⟨o0, o1, o2, o4, o3⟩ := hone x (Finset.mem_coe.mp hx)
    rcases inA_of_beyond h hin hG habx na nb nc nd ne with A0 | A1 | A2 | A3 | A4
    · rw [o0 A0] at j1; simp at j1
    · rw [o1 A1] at j1; simp at j1
    · -- `x = q2`: a point of `B_2` cannot lie inside `q0 q1 b a q4`
      rw [o2 A2] at j1 j2 j3 j4 j5
      have uf58 : 0 < det3 b e q4 := by
        have g := det3_gp b a d e q4
        have ur59 : det3 b a d < 0 := by
          have ee : det3 b a d = -det3 a b d := by unfold det3; ring
          linarith only [ee, h2]
        have ur60 : det3 b a e < 0 := by
          have ee : det3 b a e = -det3 a b e := by unfold det3; ring
          linarith only [ee, h3]
        have up61 : det3 b a e * det3 b d q4 < 0 := mul_neg_of_neg_of_pos ur60 uf46
        have ur62 : 0 < det3 b a q4 := by
          have ee : det3 b a q4 = -det3 a b q4 := by unfold det3; ring
          linarith only [ee, q4_5]
        have up63 : 0 < det3 b a q4 * det3 b d e := mul_pos ur62 h9
        exact pos_of_mul_neg_neg ur59 (by linarith only [g, up61, up63] : det3 b a d * det3 b e q4 < 0)
      have uf162 : 0 < det3 e q2 q4 := by
        have g := det3_gp e b d q2 q4
        have ur163 : 0 < det3 e b d := by
          have ee : det3 e b d = det3 b d e := by unfold det3; ring
          linarith only [ee, h9]
        have ur164 : 0 < det3 e d q4 := by
          have ee : det3 e d q4 = -det3 d e q4 := by unfold det3; ring
          linarith only [ee, q4_4]
        have up165 : 0 < det3 e b q2 * det3 e d q4 := mul_pos uf56 ur164
        have ur166 : det3 e b q4 < 0 := by
          have ee : det3 e b q4 = -det3 b e q4 := by unfold det3; ring
          linarith only [ee, uf58]
        have ur167 : 0 < det3 e d q2 := by
          have ee : det3 e d q2 = -det3 d e q2 := by unfold det3; ring
          linarith only [ee, q2_5]
        have up168 : det3 e b q4 * det3 e d q2 < 0 := mul_neg_of_neg_of_pos ur166 ur167
        exact pos_of_mul_pos_pos ur163 (by linarith only [g, up165, up168] : 0 < det3 e b d * det3 e q2 q4)
      have uf214 : 0 < det3 e a q2 := by
        have g := det3_gp e a b q0 q2
        have ur215 : det3 e b q0 < 0 := by
          have ee : det3 e b q0 = -det3 b e q0 := by unfold det3; ring
          linarith only [ee, uf48]
        have ur216 : 0 < det3 e a b := by
          have ee : det3 e a b = det3 a b e := by unfold det3; ring
          linarith only [ee, h3]
        have up217 : 0 < det3 e a b * det3 e q0 q2 := mul_pos ur216 uf151
        have up218 : det3 e a q0 * det3 e b q2 < 0 := mul_neg_of_neg_of_pos q0_4 uf56
        exact pos_of_mul_neg_neg' ur215 (by linarith only [g, up217, up218] : det3 e a q2 * det3 e b q0 < 0)
      have uf233 : det3 q2 a q4 < 0 := by
        have g := det3_gp q2 a e q0 q4
        have ur234 : 0 < det3 q2 e q0 := by
          have ee : det3 q2 e q0 = det3 e q0 q2 := by unfold det3; ring
          linarith only [ee, uf151]
        have ur235 : det3 q2 a e < 0 := by
          have ee : det3 q2 a e = -det3 e a q2 := by unfold det3; ring
          linarith only [ee, uf214]
        have ur236 : det3 q2 q0 q4 < 0 := by
          have ee : det3 q2 q0 q4 = -det3 q0 q2 q4 := by unfold det3; ring
          linarith only [ee, uf208]
        have up237 : 0 < det3 q2 a e * det3 q2 q0 q4 := mul_pos_of_neg_of_neg ur235 ur236
        have ur238 : 0 < det3 q2 a q0 := by
          have ee : det3 q2 a q0 = -det3 q0 a q2 := by unfold det3; ring
          linarith only [ee, uf219]
        have ur239 : det3 q2 e q4 < 0 := by
          have ee : det3 q2 e q4 = -det3 e q2 q4 := by unfold det3; ring
          linarith only [ee, uf162]
        have up240 : det3 q2 a q0 * det3 q2 e q4 < 0 := mul_neg_of_pos_of_neg ur238 ur239
        exact neg_of_mul_neg_pos' ur234 (by linarith only [g, up237, up240] : det3 q2 a q4 * det3 q2 e q0 < 0)
      have uf254 : det3 q2 b q4 < 0 := by
        have g := det3_gp q2 b e q0 q4
        have ur255 : 0 < det3 q2 e q0 := by
          have ee : det3 q2 e q0 = det3 e q0 q2 := by unfold det3; ring
          linarith only [ee, uf151]
        have ur256 : det3 q2 b e < 0 := by
          have ee : det3 q2 b e = -det3 e b q2 := by unfold det3; ring
          linarith only [ee, uf56]
        have ur257 : det3 q2 q0 q4 < 0 := by
          have ee : det3 q2 q0 q4 = -det3 q0 q2 q4 := by unfold det3; ring
          linarith only [ee, uf208]
        have up258 : 0 < det3 q2 b e * det3 q2 q0 q4 := mul_pos_of_neg_of_neg ur256 ur257
        have ur259 : 0 < det3 q2 b q0 := by
          have ee : det3 q2 b q0 = det3 b q0 q2 := by unfold det3; ring
          linarith only [ee, uf82]
        have ur260 : det3 q2 e q4 < 0 := by
          have ee : det3 q2 e q4 = -det3 e q2 q4 := by unfold det3; ring
          linarith only [ee, uf162]
        have up261 : det3 q2 b q0 * det3 q2 e q4 < 0 := mul_neg_of_pos_of_neg ur259 ur260
        exact neg_of_mul_neg_pos' ur255 (by linarith only [g, up258, up261] : det3 q2 b q4 * det3 q2 e q0 < 0)
      have uf332 : 0 < det3 a b q2 := by
        have g := det3_gp a b e q2 q4
        have ur333 : 0 < det3 a e q4 := by
          have ee : det3 a e q4 = -det3 e a q4 := by unfold det3; ring
          linarith only [ee, q4_2]
        have ur334 : 0 < det3 a q2 q4 := by
          have ee : det3 a q2 q4 = -det3 q2 a q4 := by unfold det3; ring
          linarith only [ee, uf233]
        have up335 : 0 < det3 a b e * det3 a q2 q4 := mul_pos h3 ur334
        have ur336 : det3 a e q2 < 0 := by
          have ee : det3 a e q2 = -det3 e a q2 := by unfold det3; ring
          linarith only [ee, uf214]
        have up337 : 0 < det3 a b q4 * det3 a e q2 := mul_pos_of_neg_of_neg q4_5 ur336
        exact pos_of_mul_pos_pos' ur333 (by linarith only [g, up335, up337] : 0 < det3 a b q2 * det3 a e q4)
      have uf338 : 0 < det3 b c q4 := by
        have g := det3_gp b a c q2 q4
        have ur339 : det3 b a q2 < 0 := by
          have ee : det3 b a q2 = -det3 a b q2 := by unfold det3; ring
          linarith only [ee, uf332]
        have ur340 : det3 b a c < 0 := by
          have ee : det3 b a c = -det3 a b c := by unfold det3; ring
          linarith only [ee, h1]
        have ur341 : 0 < det3 b q2 q4 := by
          have ee : det3 b q2 q4 = -det3 q2 b q4 := by unfold det3; ring
          linarith only [ee, uf254]
        have up342 : det3 b a c * det3 b q2 q4 < 0 := mul_neg_of_neg_of_pos ur340 ur341
        have ur343 : 0 < det3 b a q4 := by
          have ee : det3 b a q4 = -det3 a b q4 := by unfold det3; ring
          linarith only [ee, q4_5]
        have up344 : det3 b a q4 * det3 b c q2 < 0 := mul_neg_of_pos_of_neg ur343 q2_4
        exact pos_of_mul_neg_neg ur339 (by linarith only [g, up342, up344] : det3 b a q2 * det3 b c q4 < 0)
      have cc101 : det3 b a q2 < 0 := by
        have g := det3_gp b a c q2 q4
        have cr102 : det3 b a c < 0 := by
          have ee : det3 b a c = -det3 a b c := by unfold det3; ring
          linarith only [ee, h1]
        have cr103 : 0 < det3 b q2 q4 := by
          have ee : det3 b q2 q4 = -det3 q2 b q4 := by unfold det3; ring
          linarith only [ee, uf254]
        have cp104 : det3 b a c * det3 b q2 q4 < 0 := mul_neg_of_neg_of_pos cr102 cr103
        have cr105 : 0 < det3 b a q4 := by
          have ee : det3 b a q4 = -det3 a b q4 := by unfold det3; ring
          linarith only [ee, q4_5]
        have cp106 : det3 b a q4 * det3 b c q2 < 0 := mul_neg_of_pos_of_neg cr105 q2_4
        exact neg_of_mul_neg_pos' uf338 (by linarith only [g, cp104, cp106] : det3 b a q2 * det3 b c q4 < 0)
      have cK : 0 < det3 b a q2 := j3
      linarith only [cK, cc101]
    · exact o3 A3
    · rw [o4 A4] at j5; simp at j5

/- ===== from hole_in_A.lean ===== -/

/-
Worker W4 node file for the blueprint: node
`lem:hole_of_three_in_A` (Harborth's "`g(5) ≤ 17`" paragraph). Statement frozen from the
blueprint; the definitions `det3`, `Conv5`, `Inside5`, `IsHole5`, `InA`, `InB`, `GConv` and the
basic lemmas are copied verbatim from it (nodes `lem:det3_basic`, `lem:conv5_rot`).

Informal proof (following Harborth's paragraph; his text picks "a third point `T`" without
specifying it further, so the choice of `T` and of the closing point `U` below, and the
sub-cases that follow, are our own completion). Let `W` be the points of
`P` in `A_0`, `Q ∈ W` nearest to the line `a b`.
* If some `R ∈ W` lies on the `b`-side of `a Q`, take such `R` nearest to the line `Q b`:
  `a Q R b m` is a hole. Mirror image: `R` on the `a`-side of `Q b`.
* Otherwise every other point of `W` lies in the cone at `Q` beyond `a Q` and `Q b`. Let `S`,
  `T` be the second and third nearest points to `a b`. If `T` is right of `Q → S`, the
  quadrilateral `a T S Q` is convex and `W`-empty (every interior point is nearer to `a b` than
  `T`); `e` is right of `a → T`, right of `a → Q` and (the key sign fact `claimL`) left of
  `T → S`, so the set `V` of such points of `P` is nonempty, and `U ∈ V` with the triangle
  `a U T` of least area closes a hole `a U T S Q`. If `T` is left of `Q → S` the mirror image
  (`b` for `a`, `c` for `e`) applies.

All chirality-dependent lemmas are proved once for an abstract orientation function `D`
satisfying the sign identities of `det3` (`Ori`), and instantiated at `det3` and at `-det3`
with the labels `(b, a, e, d, c)`; this gives the mirror cases for free.

No `sorry`, `native_decide`, or extra axioms.
-/

open EuclideanGeometry Topology

/- ### Copied verbatim from Blueprint.lean (`lem:det3_basic`) -/

/- ### Pentagons in sign language (copied verbatim) -/

/- Sign division helpers (copied; one more added). -/

/- ### An abstract orientation function

Everything below is proved for any `D` with the sign identities of `det3`; the mirror image of
a configuration is handled by `D = -det3` with the labels reversed. -/

/-- The identities of `det3` used in the sign-chasing proofs. -/
structure Ori (D : ℝ² → ℝ² → ℝ² → ℝ) : Prop where
  swap12 : ∀ p q r, D q p r = -D p q r
  swap23 : ∀ p q r, D p r q = -D p q r
  cyc : ∀ p q r, D q r p = D p q r
  cyc' : ∀ p q r, D r p q = D p q r
  self1 : ∀ p r, D p p r = 0
  self2 : ∀ p q, D p q q = 0
  self3 : ∀ p q, D p q p = 0
  add : ∀ a b c x, D a b x + D b c x + D c a x = D a b c
  gp : ∀ x a b c d, D x a b * D x c d - D x a c * D x b d + D x a d * D x b c = 0
  /-- Barycentric expansion of the affine function `D u v ·` over the triangle `p q r`. -/
  tri : ∀ p q r u v x,
    D p q r * D u v x = D x q r * D u v p + D p x r * D u v q + D p q x * D u v r

theorem ori_det3 : Ori det3 :=
  ⟨det3_swap12, det3_swap23, det3_cyc, det3_cyc', det3_self_12, det3_self_second,
    det3_self_first, det3_add, det3_gp, fun p q r u v x => by unfold det3; ring⟩

/-- The mirror orientation. -/
noncomputable def Dneg (p q r : ℝ²) : ℝ := -det3 p q r

theorem ori_neg : Ori Dneg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [Dneg] <;>
    (unfold det3; ring)

/-- Convexity, interior, hole and region predicates for an abstract `D`. -/
def Conv5D (D : ℝ² → ℝ² → ℝ² → ℝ) (a b c d e : ℝ²) : Prop :=
  0 < D a b c ∧ 0 < D a b d ∧ 0 < D a b e ∧ 0 < D a c d ∧ 0 < D a c e ∧
    0 < D a d e ∧ 0 < D b c d ∧ 0 < D b c e ∧ 0 < D b d e ∧ 0 < D c d e

def Inside5D (D : ℝ² → ℝ² → ℝ² → ℝ) (a b c d e x : ℝ²) : Prop :=
  0 < D a b x ∧ 0 < D b c x ∧ 0 < D c d x ∧ 0 < D d e x ∧ 0 < D e a x

def IsHole5D (D : ℝ² → ℝ² → ℝ² → ℝ) (P : Set ℝ²) (a b c d e : ℝ²) : Prop :=
  a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧ e ∈ P ∧ Conv5D D a b c d e ∧
    ∀ x ∈ P, ¬ Inside5D D a b c d e x

def InAD (D : ℝ² → ℝ² → ℝ² → ℝ) (a b m x : ℝ²) : Prop :=
  D a m x < 0 ∧ D a b x < 0 ∧ D m b x < 0

/-- At `D = det3` the abstract predicates are the blueprint ones. -/
lemma isHole5D_det3 {P : Set ℝ²} {a b c d e : ℝ²} (h : IsHole5D det3 P a b c d e) :
    IsHole5 P a b c d e := h

lemma det3_rev (p q r : ℝ²) : det3 r q p = -det3 p q r := by unfold det3; ring

/-- At `D = -det3` with reversed labels, the abstract predicates are the blueprint ones. -/
lemma inAD_neg_iff {a b m x : ℝ²} : InAD Dneg b a m x ↔ InA a b m x := by
  simp only [InAD, InA, Dneg, det3_swap12 m b x, det3_swap12 a b x, det3_swap12 a m x]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

lemma inside5D_neg_iff {a b c d e x : ℝ²} :
    Inside5D Dneg b a e d c x ↔ Inside5 a b c d e x := by
  simp only [Inside5D, Inside5, Dneg, det3_swap12 a b x, det3_swap12 e a x, det3_swap12 d e x,
    det3_swap12 c d x, det3_swap12 b c x]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma conv5D_neg {a b c d e : ℝ²} (h : Conv5 a b c d e) : Conv5D Dneg b a e d c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [Conv5D, Dneg, det3_swap12 a b e, det3_swap12 a b d, det3_swap12 a b c,
    det3_swap23 b d e, det3_swap23 b c e, det3_swap23 b c d, det3_swap23 a d e,
    det3_swap23 a c e, det3_swap23 a c d, det3_rev c d e]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

lemma isHole5D_neg {P : Set ℝ²} {a b c d e : ℝ²} (h : IsHole5D Dneg P a b c d e) :
    IsHole5 P e d c b a := by
  obtain ⟨ha, hb, hc, hd, he, hconv, hemp⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hconv
  simp only [Dneg] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine ⟨he, hd, hc, hb, ha, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [det3_rev c d e]; linarith
    · rw [det3_rev b d e]; linarith
    · rw [det3_rev a d e]; linarith
    · rw [det3_rev b c e]; linarith
    · rw [det3_rev a c e]; linarith
    · rw [det3_rev a b e]; linarith
    · rw [det3_rev b c d]; linarith
    · rw [det3_rev a c d]; linarith
    · rw [det3_rev a b d]; linarith
    · rw [det3_rev a b c]; linarith
  · intro x hx hxin
    obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
    apply hemp x hx
    simp only [Inside5D, Dneg]
    exact ⟨by linarith [det3_swap12 a b x], by linarith [det3_swap12 b c x],
      by linarith [det3_swap12 c d x], by linarith [det3_swap12 d e x],
      by linarith [det3_swap12 e a x]⟩

namespace Ori

variable {D : ℝ² → ℝ² → ℝ² → ℝ} (hD : Ori D)

include hD

/-- Inside the triangle `p q r`, an affine function is above `k` if it is at the vertices
(strictly at `r`). -/
lemma tri_gt {p q r u v x : ℝ²} {k : ℝ} (hpqr : 0 < D p q r) (h1 : 0 < D p q x)
    (h2 : 0 < D q r x) (h3 : 0 < D r p x) (hp : k ≤ D u v p) (hq : k ≤ D u v q)
    (hr : k < D u v r) : k < D u v x := by
  have t := hD.tri p q r u v x
  have a1 := hD.add p q r x
  have c1 : D q r x = D x q r := hD.cyc x q r
  have c2 : D r p x = D p x r := hD.cyc' p x r
  have t' : D p q r * D u v x = D q r x * D u v p + D r p x * D u v q + D p q x * D u v r := by
    rw [c1, c2]; exact t
  have key : D p q r * (D u v x - k) =
      D q r x * (D u v p - k) + D r p x * (D u v q - k) + D p q x * (D u v r - k) := by
    linear_combination t' + k * a1
  have m1 : 0 ≤ D q r x * (D u v p - k) := mul_nonneg h2.le (by linarith)
  have m2 : 0 ≤ D r p x * (D u v q - k) := mul_nonneg h3.le (by linarith)
  have m3 : 0 < D p q x * (D u v r - k) := mul_pos h1 (by linarith)
  have : 0 < D p q r * (D u v x - k) := by rw [key]; linarith
  have := pos_of_mul_pos_pos hpqr this
  linarith

lemma tri_lt {p q r u v x : ℝ²} {k : ℝ} (hpqr : 0 < D p q r) (h1 : 0 < D p q x)
    (h2 : 0 < D q r x) (h3 : 0 < D r p x) (hp : D u v p ≤ k) (hq : D u v q ≤ k)
    (hr : D u v r < k) : D u v x < k := by
  have := hD.tri_gt (u := v) (v := u) (k := -k) hpqr h1 h2 h3
    (by rw [hD.swap12 u v p]; linarith) (by rw [hD.swap12 u v q]; linarith)
    (by rw [hD.swap12 u v r]; linarith)
  rw [hD.swap12 u v x] at this
  linarith

/-- `T` right of `Q → S` and at least as far from `a b` as `S` is right of `a → S`. -/
lemma right_of_aS {a b Q S T : ℝ²} (hQS : D a Q S < 0) (hQST : D Q S T < 0)
    (hsQ : D a b S ≤ D a b Q) (hsT : D a b T ≤ D a b S) (hS : D a b S < 0) : 0 < D a T S := by
  have t := hD.tri a Q S a b T
  have z : D a b a = 0 := hD.self3 a b
  have ad := hD.add a Q S T
  have c1 : D S a T = D a T S := hD.cyc' a T S
  have I2 : D a Q S * (D a b T - D a b S) =
      D a T S * (D a b Q - D a b S) - D Q S T * D a b S := by
    rw [c1] at ad; rw [z] at t; linear_combination t + D a b S * ad
  by_contra hcon
  push_neg at hcon
  have m1 : 0 ≤ D a Q S * (D a b T - D a b S) :=
    mul_nonneg_of_nonpos_of_nonpos hQS.le (by linarith)
  have m2 : D a T S * (D a b Q - D a b S) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inr ⟨hcon, by linarith⟩)
  have m3 : 0 < D Q S T * D a b S := mul_pos_of_neg_of_neg hQST hS
  linarith

/-- The key sign fact: with `Q` nearest to `a b`, `S` second nearest and in the cone at `Q`,
`T` third nearest and right of `Q → S`, the vertex `e` (left of `a → b`, with `Q` right of
`e → a`) is left of `T → S`. -/
lemma claimL {a b e Q S T : ℝ²} (habe : 0 < D a b e) (heQ : D e a Q < 0) (hQ : D a b Q < 0)
    (hS : D a b S < 0) (hsQ : D a b S ≤ D a b Q) (hsT : D a b T ≤ D a b S) (hQS : D a Q S < 0)
    (hQbS : D Q b S < 0) (hQST : D Q S T < 0) : 0 < D T S e := by
  -- `e` is left of `Q → b`
  have ad1 := hD.add e a b Q
  have c0 : D e a b = D a b e := hD.cyc' a b e
  have hQbe : 0 < D Q b e := by rw [hD.cyc' b e Q]; linarith
  -- `e` is right of `Q → S`
  have hQSe : D Q S e < 0 := by
    have g := hD.gp Q a b S e
    have e1 : D Q a b = D a b Q := hD.cyc' a b Q
    have e2 : D Q a S = -D a Q S := by rw [hD.cyc' a S Q]; exact hD.swap23 a Q S
    have e3 : D Q a e = -D e a Q := by rw [hD.cyc' a e Q, hD.swap23 a Q e, hD.cyc e a Q]
    have p1 : 0 < D Q a S * D Q b e := by rw [e2]; exact mul_pos (by linarith) hQbe
    have p2 : D Q a e * D Q b S < 0 := by rw [e3]; exact mul_neg_of_pos_of_neg (by linarith) hQbS
    have : 0 < D Q a b * D Q S e := by linarith
    rw [e1] at this
    exact neg_of_mul_pos_neg hQ this
  -- `e` is right of `a → S`
  have haSe : D a S e < 0 := by
    have g := hD.gp a Q S e b
    have f1 : D a e b = -D a b e := hD.swap23 a b e
    have f2 : D a Q e = D e a Q := hD.cyc e a Q
    have f3 : D a S b = -D a b S := hD.swap23 a b S
    have f4 : D a Q b = -D a b Q := hD.swap23 a b Q
    have p1 : 0 < D a Q S * D a e b := by rw [f1]; exact mul_pos_of_neg_of_neg hQS (by linarith)
    have p2 : D a Q e * D a S b < 0 := by
      rw [f2, f3]; exact mul_neg_of_neg_of_pos heQ (by linarith)
    have : D a Q b * D a S e < 0 := by linarith
    rw [f4] at this
    exact neg_of_mul_neg_pos (by linarith) this
  have haTS : 0 < D a T S := hD.right_of_aS hQS hQST hsQ hsT hS
  -- three identities
  have t1 := hD.tri a Q S S e T
  have z1 : D S e S = 0 := hD.self3 S e
  have k1 : D S e T = D T S e := hD.cyc T S e
  have k2 : D S e a = D a S e := hD.cyc a S e
  have k3 : D S e Q = D Q S e := hD.cyc Q S e
  have I1 : D a Q S * D T S e = D T Q S * D a S e + D a T S * D Q S e := by
    rw [k1, k2, k3, z1] at t1; linear_combination t1
  have t2 := hD.tri a Q S a b T
  have z2 : D a b a = 0 := hD.self3 a b
  have ad2 := hD.add a Q S T
  have c2 : D S a T = D a T S := hD.cyc' a T S
  have I2 : D a Q S * (D a b T - D a b S) =
      D a T S * (D a b Q - D a b S) - D Q S T * D a b S := by
    rw [c2] at ad2; rw [z2] at t2; linear_combination t2 + D a b S * ad2
  have t3 := hD.tri a Q S a b e
  have ad3 := hD.add a Q S e
  have c3 : D S a e = -D a S e := by rw [hD.cyc' a e S]; exact hD.swap23 a S e
  have c4 : D a e S = -D a S e := hD.swap23 a S e
  have I3 : D a b S * D Q S e + (D a b Q - D a b S) * D a S e =
      -(D a Q S * (D a b e - D a b S)) := by
    rw [z2, c4] at t3; rw [c3] at ad3; linear_combination t3 + D a b S * ad3
  have hC : D T Q S = D Q S T := hD.cyc' Q S T
  rw [hC] at I1
  -- combine
  have m1 : 0 ≤ D a Q S * (D a b T - D a b S) :=
    mul_nonneg_of_nonpos_of_nonpos hQS.le (by linarith)
  have m2 : D Q S e * (D a T S * (D a b Q - D a b S)) ≤ D Q S e * (D Q S T * D a b S) :=
    mul_le_mul_of_nonpos_left (by linarith) hQSe.le
  have hCA : 0 < D Q S T * D a Q S := mul_pos_of_neg_of_neg hQST hQS
  have m3 : 0 < (D Q S T * D a Q S) * (D a b e - D a b S) := mul_pos hCA (by linarith)
  have I3' : D Q S T * (D a b S * D Q S e + (D a b Q - D a b S) * D a S e) =
      D Q S T * (-(D a Q S * (D a b e - D a b S))) := by rw [I3]
  have eq1 : (D a b Q - D a b S) * (D Q S T * D a S e + D a T S * D Q S e) =
      (D Q S e * (D a T S * (D a b Q - D a b S)) - D Q S e * (D Q S T * D a b S)) +
        D Q S T * (D a b S * D Q S e + (D a b Q - D a b S) * D a S e) := by ring
  have key : (D a b Q - D a b S) * (D a Q S * D T S e) < 0 := by
    rw [I1, eq1]; linarith
  by_contra hB
  push_neg at hB
  have : 0 ≤ (D a b Q - D a b S) * (D a Q S * D T S e) :=
    mul_nonneg (by linarith) (mul_nonneg_of_nonpos_of_nonpos hQS.le hB)
  linarith

/-- Case 1: `R ∈ A_0` on the `b`-side of `a Q`, nearest to the line `Q b` among such points:
`a Q R b m` is a hole. -/
lemma hole_case1 {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hm : m ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (huniq : ∀ x ∈ P, Inside5D D a b c d e x → x = m)
    {Q R : ℝ²} (hQ : Q ∈ P) (hQA : InAD D a b m Q)
    (hQmax : ∀ x ∈ P, InAD D a b m x → D a b x ≤ D a b Q)
    (hR : R ∈ P) (hRA : InAD D a b m R) (hR1 : 0 < D a Q R)
    (hRmax : ∀ x ∈ P, InAD D a b m x → 0 < D a Q x → D Q b x ≤ D Q b R) :
    IsHole5D D (P : Set ℝ²) a Q R b m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨rA1, rA2, rA3⟩ := hRA
  have hQbR : D Q b R < 0 := by
    have ad := hD.add a Q b R
    have s1 : D b a R = -D a b R := hD.swap12 a b R
    have s2 : D a Q b = -D a b Q := hD.swap23 a b Q
    have := hQmax R hR ⟨rA1, rA2, rA3⟩
    linarith
  have cQRm : 0 < D Q R m := by
    have g := hD.gp Q a b R m
    have e1 : D Q a b = D a b Q := hD.cyc' a b Q
    have e2 : D Q a R = -D a Q R := by rw [hD.cyc' a R Q]; exact hD.swap23 a Q R
    have e3 : D Q a m = D a m Q := hD.cyc' a m Q
    have e4 : D Q b m = -D m b Q := by rw [hD.cyc' b m Q]; exact hD.swap12 m b Q
    have p1 : D Q a R * D Q b m < 0 := by
      rw [e2, e4, neg_mul_neg]; exact mul_neg_of_pos_of_neg hR1 qA3
    have p2 : 0 < D Q a m * D Q b R := by rw [e3]; exact mul_pos_of_neg_of_neg qA1 hQbR
    have : D Q a b * D Q R m < 0 := by linarith
    rw [e1] at this
    exact pos_of_mul_neg_neg qA2 this
  have cRbm : 0 < D R b m := by rw [hD.cyc' b m R, hD.swap12 m b R]; linarith
  have cQbm : 0 < D Q b m := by rw [hD.cyc' b m Q, hD.swap12 m b Q]; linarith
  refine ⟨ha, hQ, hR, hb, hm, ⟨hR1, ?_, ?_, ?_, ?_, i1, ?_, cQRm, cQbm, cRbm⟩, ?_⟩
  · rw [hD.swap23 a b Q]; linarith
  · rw [hD.swap23 a m Q]; linarith
  · rw [hD.swap23 a b R]; linarith
  · rw [hD.swap23 a m R]; linarith
  · rw [hD.swap23 Q b R]; linarith
  intro x hx hxin
  obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
  have hx' : x ∈ P := by simpa using hx
  have xA1 : D a m x < 0 := by rw [hD.swap12 m a x]; linarith
  have xA3 : D m b x < 0 := by rw [hD.swap12 b m x]; linarith
  rcases lt_trichotomy (D a b x) 0 with hlt | heq | hgt
  · have hmax := hRmax x hx' ⟨xA1, hlt, xA3⟩ j1
    have ad := hD.add Q R b x
    have s1 : D b Q x = -D Q b x := hD.swap12 Q b x
    have s2 : D Q R b = -D Q b R := hD.swap23 Q b R
    linarith
  · have hxa : x ≠ a := by rintro rfl; rw [hD.self3] at j1; exact lt_irrefl _ j1
    have hxb : x ≠ b := by rintro rfl; rw [hD.self2] at j3; exact lt_irrefl _ j3
    have hab : a ≠ b := by rintro rfl; rw [hD.self1] at i1; exact lt_irrefl _ i1
    exact hnz a ha b hb x hx' hab hxb.symm hxa.symm heq
  · have hbcx : 0 < D b c x :=
      hD.tri_gt (k := 0) i1 hgt j4 j5 (by rw [hD.cyc a b c]; exact h1.le)
        (hD.self3 b c).symm.le i2
    have hcdx : 0 < D c d x :=
      hD.tri_gt (k := 0) i1 hgt j4 j5 (by rw [hD.cyc a c d]; exact h4.le)
        (by rw [hD.cyc b c d]; exact h7.le) i3
    have hdex : 0 < D d e x :=
      hD.tri_gt (k := 0) i1 hgt j4 j5 (by rw [hD.cyc a d e]; exact h6.le)
        (by rw [hD.cyc b d e]; exact h9.le) i4
    have heax : 0 < D e a x :=
      hD.tri_gt (k := 0) i1 hgt j4 j5 (hD.self2 e a).symm.le
        (by rw [hD.cyc' a b e]; exact h3.le) i5
    have hxm := huniq x hx' ⟨hgt, hbcx, hcdx, hdex, heax⟩
    subst hxm
    rw [hD.self2] at j4
    exact lt_irrefl _ j4

/-- Case 3 (left): `Q, S, T` the three points of `A_0` nearest to `a b`, `T` right of
`Q → S`, every other point of `A_0` right of `a → Q`, and `U` the point right of `a → T`,
left of `T → S`, right of `a → Q` with the triangle `a U T` of least area: `a U T S Q` is a
hole. -/
lemma hole_case3 {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m : ℝ²} (ha : a ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    {Q S T U : ℝ²} (hQ : Q ∈ P) (hS : S ∈ P) (hT : T ∈ P) (hU : U ∈ P)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (hTA : InAD D a b m T)
    (hSQ : S ≠ Q) (hTQ : T ≠ Q) (hTS : T ≠ S)
    (hsQ : D a b S ≤ D a b Q) (hsT : D a b T ≤ D a b S)
    (hTmax : ∀ x ∈ P, InAD D a b m x → x ≠ Q → x ≠ S → D a b x ≤ D a b T)
    (hC : ∀ x ∈ P, InAD D a b m x → x ≠ Q → D a Q x < 0)
    (hQST : D Q S T < 0)
    (hU1 : D a T U < 0) (hU2 : 0 < D T S U) (hU3 : D a Q U < 0)
    (hUmin : ∀ u ∈ P, D a T u < 0 → 0 < D T S u → D a Q u < 0 → D T a U ≤ D T a u) :
    IsHole5D D (P : Set ℝ²) a U T S Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  obtain ⟨tA1, tA2, tA3⟩ := hTA
  have hQS : D a Q S < 0 := hC S hS ⟨sA1, sA2, sA3⟩ hSQ
  have hQT : D a Q T < 0 := hC T hT ⟨tA1, tA2, tA3⟩ hTQ
  have haTS : 0 < D a T S := hD.right_of_aS hQS hQST hsQ hsT sA2
  have fr : 0 < D a S Q := by rw [hD.swap23 a Q S]; linarith
  -- convexity
  have c2 : 0 < D a U S := by
    have g := hD.gp a T Q S U
    have e1 : D a T Q = -D a Q T := hD.swap23 a Q T
    have p1 : D a T S * D a Q U < 0 := mul_neg_of_pos_of_neg haTS hU3
    have p2 : 0 < D a T U * D a Q S := mul_pos_of_neg_of_neg hU1 hQS
    have : D a T Q * D a S U < 0 := by linarith
    rw [e1] at this
    have := neg_of_mul_neg_pos (by linarith) this
    rw [hD.swap23 a S U]; linarith
  have c8 : 0 < D U T Q := by
    have g := hD.gp T S a Q U
    have e1 : D T S a = D a T S := hD.cyc a T S
    have e2 : D T S Q = -D Q S T := by rw [hD.swap23 T Q S, hD.cyc' Q S T]
    have e3 : D T a U = -D a T U := hD.swap12 a T U
    have e4 : D T a Q = D a Q T := by rw [hD.swap12 a T Q, hD.swap23 a Q T]; ring
    have p1 : 0 < D T S Q * D T a U := by
      rw [e2, e3, neg_mul_neg]; exact mul_pos_of_neg_of_neg hQST hU1
    have p2 : D T S U * D T a Q < 0 := by rw [e4]; exact mul_neg_of_pos_of_neg hU2 hQT
    have : 0 < D T S a * D T Q U := by linarith
    rw [e1] at this
    have := pos_of_mul_pos_pos haTS this
    rw [hD.cyc' T Q U]; exact this
  have c9 : 0 < D U S Q := by
    have g := hD.gp S T a Q U
    have e1 : D S T a = -D a T S := by rw [hD.cyc' T a S, hD.swap12 a T S]
    have e2 : D S T Q = D Q S T := hD.cyc Q S T
    have e3 : D S a U = D a U S := hD.cyc' a U S
    have e4 : D S T U = -D T S U := hD.swap12 T S U
    have e5 : D S a Q = D a Q S := hD.cyc' a Q S
    have p1 : D S T Q * D S a U < 0 := by rw [e2, e3]; exact mul_neg_of_neg_of_pos hQST c2
    have p2 : 0 < D S T U * D S a Q := by
      rw [e4, e5]; exact mul_pos_of_neg_of_neg (by linarith) hQS
    have : D S T a * D S Q U < 0 := by linarith
    rw [e1] at this
    have := pos_of_mul_neg_neg (by linarith) this
    rw [hD.cyc' S Q U]; exact this
  refine ⟨ha, hU, hT, hS, hQ, ⟨?_, c2, ?_, haTS, ?_, fr, ?_, c8, c9, ?_⟩, ?_⟩
  · rw [hD.swap23 a T U]; linarith
  · rw [hD.swap23 a Q U]; linarith
  · rw [hD.swap23 a Q T]; linarith
  · rw [hD.cyc' T S U]; exact hU2
  · rw [hD.swap23 T Q S, hD.cyc' Q S T]; linarith
  -- emptiness
  intro x hx hxin
  obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
  have hx' : x ∈ P := by simpa using hx
  have hxQ : x ≠ Q := by rintro rfl; rw [hD.self2] at j4; exact lt_irrefl _ j4
  have hxS : x ≠ S := by rintro rfl; rw [hD.self2] at j3; exact lt_irrefl _ j3
  have hxT : x ≠ T := by rintro rfl; rw [hD.self2] at j2; exact lt_irrefl _ j2
  have hxa : x ≠ a := by rintro rfl; rw [hD.self3] at j1; exact lt_irrefl _ j1
  have haT : a ≠ T := by rintro rfl; rw [hD.self1] at haTS; exact lt_irrefl _ haTS
  have haS : a ≠ S := by rintro rfl; rw [hD.self3] at sA2; exact lt_irrefl _ sA2
  have hQax : D a Q x < 0 := by rw [hD.swap12 Q a x]; linarith
  have mba : D m b a < 0 := by rw [hD.cyc a m b, hD.swap23 a b m]; linarith
  rcases lt_trichotomy (D a T x) 0 with hlt | heq | hgt
  · have hm := hUmin x hx' hlt j3 hQax
    have ad := hD.add a U T x
    have e1 : D a U T = D T a U := hD.cyc T a U
    linarith
  · exact hnz a ha T hT x hx' haT hxT.symm hxa.symm heq
  · -- `x` is inside the quadrilateral `a T S Q`: it is in `A_0` and nearer to `a b` than `T`
    have hzero : D a m a = 0 := hD.self3 a m
    have hzero' : D a b a = 0 := hD.self3 a b
    have key : InAD D a b m x ∧ D a b T < D a b x := by
      rcases lt_trichotomy (D a S x) 0 with hl | he | hg
      · have h3' : 0 < D S a x := by rw [hD.swap12 a S x]; linarith
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact hD.tri_lt (k := 0) haTS hgt j3 h3' hzero.le tA1.le sA1
        · exact hD.tri_lt (k := 0) haTS hgt j3 h3' hzero'.le tA2.le sA2
        · exact hD.tri_lt (k := 0) haTS hgt j3 h3' mba.le tA3.le sA3
        · exact hD.tri_gt (k := D a b T) (by rw [hD.cyc a T S]; exact haTS) j3 h3' hgt le_rfl
            hsT (by rw [hzero']; exact tA2)
      · exact absurd he (hnz a ha S hS x hx' haS hxS.symm hxa.symm)
      · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · exact hD.tri_lt (k := 0) fr hg j4 j5 hzero.le sA1.le qA1
        · exact hD.tri_lt (k := 0) fr hg j4 j5 hzero'.le sA2.le qA2
        · exact hD.tri_lt (k := 0) fr hg j4 j5 mba.le sA3.le qA3
        · exact hD.tri_gt (k := D a b T) (by rw [hD.cyc a S Q]; exact fr) j4 j5 hg hsT
            (hsT.trans hsQ) (by rw [hzero']; exact tA2)
    have := hTmax x hx' key.1 hxQ hxS
    linarith [key.2]

end Ori

/- ### The node -/

/-- Harborth's "`g(5) ≤ 17`" paragraph: three points of `P` in `B_0` give a hole
(nearest point `Q`, second nearest `S`, third `T`, and the rotating line from `T` through `a`). -/
theorem hole_of_three_in_A (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    (hB : ∀ x ∈ P, InA a b m x → InB e a b c m x)
    {x y z : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxA : InA a b m x) (hyA : InA a b m y) (hzA : InA a b m z) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  classical
  have hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → det3 x y z ≠ 0 :=
    fun x hx y hy z hz hxy hyz hxz =>
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (Finset.mem_coe.mpr hz) hxy hyz hxz
  have hnz' : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → Dneg x y z ≠ 0 :=
    fun x hx y hy z hz hxy hyz hxz => neg_ne_zero.mpr (hnz x hx y hy z hz hxy hyz hxz)
  set W := P.filter (fun w => InA a b m w) with hW
  have memW : ∀ w, w ∈ W ↔ w ∈ P ∧ InA a b m w := fun w => Finset.mem_filter
  have hxW : x ∈ W := (memW x).mpr ⟨hx, hxA⟩
  have hyW : y ∈ W := (memW y).mpr ⟨hy, hyA⟩
  have hzW : z ∈ W := (memW z).mpr ⟨hz, hzA⟩
  have hin' : Inside5D Dneg b a e d c m := inside5D_neg_iff.mpr hin
  have huniq' : ∀ x ∈ P, Inside5D Dneg b a e d c x → x = m :=
    fun x hx hxin => huniq x hx (inside5D_neg_iff.mp hxin)
  -- `Q`: nearest point of `A_0` to the line `a b`
  obtain ⟨Q, hQW, hQmax⟩ := W.exists_max_image (fun w => det3 a b w) ⟨x, hxW⟩
  obtain ⟨hQP, hQA⟩ := (memW Q).mp hQW
  have hQmax' : ∀ w ∈ P, InA a b m w → det3 a b w ≤ det3 a b Q :=
    fun w hw hwA => hQmax w ((memW w).mpr ⟨hw, hwA⟩)
  have hQmax'' : ∀ w ∈ P, InAD Dneg b a m w → Dneg b a w ≤ Dneg b a Q := by
    intro w hw hwA
    have := hQmax' w hw (inAD_neg_iff.mp hwA)
    simp only [Dneg]; rw [det3_swap12 a b w, det3_swap12 a b Q]; linarith
  -- Case 1: a point of `A_0` on the `b`-side of `a Q`
  by_cases hc1 : ∃ w ∈ W, 0 < det3 a Q w
  · obtain ⟨w0, hw0, hw0'⟩ := hc1
    obtain ⟨R, hRW, hRmax⟩ := (W.filter (fun w => 0 < det3 a Q w)).exists_max_image
      (fun w => det3 Q b w) ⟨w0, Finset.mem_filter.mpr ⟨hw0, hw0'⟩⟩
    rw [Finset.mem_filter] at hRW
    obtain ⟨hRW, hR1⟩ := hRW
    obtain ⟨hRP, hRA⟩ := (memW R).mp hRW
    refine ⟨a, Q, R, b, m, isHole5D_det3 ?_⟩
    exact ori_det3.hole_case1 hnz ha hb hm h hin huniq hQP hQA hQmax' hRP hRA hR1
      (fun w hw hwA hw1 => hRmax w (Finset.mem_filter.mpr ⟨(memW w).mpr ⟨hw, hwA⟩, hw1⟩))
  -- Case 2: a point of `A_0` on the `a`-side of `Q b` (mirror of Case 1)
  by_cases hc2 : ∃ w ∈ W, 0 < Dneg b Q w
  · obtain ⟨w0, hw0, hw0'⟩ := hc2
    obtain ⟨R, hRW, hRmax⟩ := (W.filter (fun w => 0 < Dneg b Q w)).exists_max_image
      (fun w => Dneg Q a w) ⟨w0, Finset.mem_filter.mpr ⟨hw0, hw0'⟩⟩
    rw [Finset.mem_filter] at hRW
    obtain ⟨hRW, hR1⟩ := hRW
    obtain ⟨hRP, hRA⟩ := (memW R).mp hRW
    refine ⟨m, a, R, Q, b, isHole5D_neg ?_⟩
    exact ori_neg.hole_case1 hnz' hb ha hm (conv5D_neg h) hin' huniq' hQP
      (inAD_neg_iff.mpr hQA) hQmax'' hRP (inAD_neg_iff.mpr hRA) hR1
      (fun w hw hwA hw1 => hRmax w
        (Finset.mem_filter.mpr ⟨(memW w).mpr ⟨hw, inAD_neg_iff.mp hwA⟩, hw1⟩))
  -- Case 3: every other point of `A_0` is in the cone at `Q`
  push_neg at hc1 hc2
  have haQ : a ≠ Q := by
    rintro rfl; have := hQA.2.1; rw [det3_self_first] at this; exact lt_irrefl _ this
  have hbQ : b ≠ Q := by
    rintro rfl; have := hQA.2.1; rw [det3_self_second] at this; exact lt_irrefl _ this
  have hC : ∀ w ∈ P, InA a b m w → w ≠ Q → det3 a Q w < 0 ∧ det3 Q b w < 0 := by
    intro w hw hwA hwQ
    have hwW := (memW w).mpr ⟨hw, hwA⟩
    have haw : a ≠ w := by
      rintro rfl; have := hwA.2.1; rw [det3_self_first] at this; exact lt_irrefl _ this
    have hbw : b ≠ w := by
      rintro rfl; have := hwA.2.1; rw [det3_self_second] at this; exact lt_irrefl _ this
    constructor
    · exact lt_of_le_of_ne (hc1 w hwW) (hnz a ha Q hQP w hw haQ hwQ.symm haw)
    · have h2 := hc2 w hwW
      simp only [Dneg] at h2
      rw [det3_swap12 Q b w] at h2
      exact lt_of_le_of_ne (by linarith) (hnz Q hQP b hb w hw hbQ.symm hbw hwQ.symm)
  -- `S`: second nearest
  have hne1 : (W.erase Q).Nonempty := by
    by_cases hxQ : x = Q
    · exact ⟨y, Finset.mem_erase.mpr ⟨fun h => hxy (hxQ.trans h.symm), hyW⟩⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hxQ, hxW⟩⟩
  obtain ⟨S, hSW', hSmax⟩ := (W.erase Q).exists_max_image (fun w => det3 a b w) hne1
  obtain ⟨hSQ, hSW⟩ := Finset.mem_erase.mp hSW'
  obtain ⟨hSP, hSA⟩ := (memW S).mp hSW
  -- `T`: third nearest
  have hne2 : ((W.erase Q).erase S).Nonempty := by
    by_cases h1 : x ≠ Q ∧ x ≠ S
    · exact ⟨x, Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, hxW⟩⟩⟩
    by_cases h2 : y ≠ Q ∧ y ≠ S
    · exact ⟨y, Finset.mem_erase.mpr ⟨h2.2, Finset.mem_erase.mpr ⟨h2.1, hyW⟩⟩⟩
    push_neg at h1 h2
    refine ⟨z, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hzW⟩⟩⟩
    · intro hzS
      by_cases hxQ : x = Q
      · have hyQ : y ≠ Q := fun h => hxy (hxQ.trans h.symm)
        exact hyz ((h2 hyQ).trans hzS.symm)
      · exact hxz ((h1 hxQ).trans hzS.symm)
    · intro hzQ
      by_cases hxQ : x = Q
      · exact hxz (hxQ.trans hzQ.symm)
      · have hxS := h1 hxQ
        by_cases hyQ : y = Q
        · exact hyz (hyQ.trans hzQ.symm)
        · exact hxy (hxS.trans (h2 hyQ).symm)
  obtain ⟨T, hTW', hTmax⟩ := ((W.erase Q).erase S).exists_max_image (fun w => det3 a b w) hne2
  obtain ⟨hTS, hTW'⟩ := Finset.mem_erase.mp hTW'
  obtain ⟨hTQ, hTW⟩ := Finset.mem_erase.mp hTW'
  obtain ⟨hTP, hTA⟩ := (memW T).mp hTW
  have hsQ : det3 a b S ≤ det3 a b Q := hQmax S hSW
  have hsT : det3 a b T ≤ det3 a b S := hSmax T (Finset.mem_erase.mpr ⟨hTQ, hTW⟩)
  have hTmax' : ∀ w ∈ P, InA a b m w → w ≠ Q → w ≠ S → det3 a b w ≤ det3 a b T :=
    fun w hw hwA hwQ hwS =>
      hTmax w (Finset.mem_erase.mpr ⟨hwS, Finset.mem_erase.mpr ⟨hwQ, (memW w).mpr ⟨hw, hwA⟩⟩⟩)
  have hBQ := hB Q hQP hQA
  have hBS := hB S hSP hSA
  have hBT := hB T hTP hTA
  have hQST := hnz Q hQP S hSP T hTP hSQ.symm hTS.symm hTQ.symm
  rcases lt_or_gt_of_ne hQST with hneg | hpos
  · -- `T` right of `Q → S`: the pentagon `a U T S Q`
    have heV : 0 < det3 T S e :=
      ori_det3.claimL h.2.2.1 hBQ.2.1 hQA.2.1 hSA.2.1 hsQ hsT (hC S hSP hSA hSQ).1
        (hC S hSP hSA hSQ).2 hneg
    obtain ⟨U, hUV, hUmin⟩ :=
      (P.filter (fun u => det3 a T u < 0 ∧ 0 < det3 T S u ∧ det3 a Q u < 0)).exists_min_image
        (fun u => det3 T a u)
        ⟨e, Finset.mem_filter.mpr ⟨he, by rw [det3_cyc e a T]; exact hBT.2.1, heV,
          by rw [det3_cyc e a Q]; exact hBQ.2.1⟩⟩
    rw [Finset.mem_filter] at hUV
    obtain ⟨hUP, hU1, hU2, hU3⟩ := hUV
    refine ⟨a, U, T, S, Q, isHole5D_det3 ?_⟩
    exact ori_det3.hole_case3 hnz ha h hin hQP hSP hTP hUP hQA hSA hTA hSQ hTQ hTS hsQ hsT
      hTmax' (fun w hw hwA hwQ => (hC w hw hwA hwQ).1) hneg hU1 hU2 hU3
      (fun u hu h1 h2 h3 => hUmin u (Finset.mem_filter.mpr ⟨hu, h1, h2, h3⟩))
  · -- `T` left of `Q → S`: mirror image, the pentagon `b Q S T U`
    have hsQ' : Dneg b a S ≤ Dneg b a Q := by
      simp only [Dneg]; rw [det3_swap12 a b S, det3_swap12 a b Q]; linarith
    have hsT' : Dneg b a T ≤ Dneg b a S := by
      simp only [Dneg]; rw [det3_swap12 a b S, det3_swap12 a b T]; linarith
    have hTmax'' : ∀ w ∈ P, InAD Dneg b a m w → w ≠ Q → w ≠ S → Dneg b a w ≤ Dneg b a T := by
      intro w hw hwA hwQ hwS
      have := hTmax' w hw (inAD_neg_iff.mp hwA) hwQ hwS
      simp only [Dneg]; rw [det3_swap12 a b w, det3_swap12 a b T]; linarith
    have hC' : ∀ w ∈ P, InAD Dneg b a m w → w ≠ Q → Dneg b Q w < 0 := by
      intro w hw hwA hwQ
      have := (hC w hw (inAD_neg_iff.mp hwA) hwQ).2
      simp only [Dneg]; rw [det3_swap12 Q b w]; linarith
    have hQST' : Dneg Q S T < 0 := by simp only [Dneg]; linarith
    have hcV : 0 < Dneg T S c := by
      have := ori_neg.claimL (a := b) (b := a) (e := c) (Q := Q) (S := S) (T := T)
        (by simp only [Dneg]; rw [det3_swap12 a b c]; linarith [h.1])
        (by simp only [Dneg]; rw [det3_swap12 b c Q]; linarith [hBQ.2.2])
        (by simp only [Dneg]; rw [det3_swap12 a b Q]; linarith [hQA.2.1])
        (by simp only [Dneg]; rw [det3_swap12 a b S]; linarith [hSA.2.1])
        hsQ' hsT'
        (by simp only [Dneg]; rw [det3_swap12 Q b S]; linarith [(hC S hSP hSA hSQ).2])
        (by simp only [Dneg]; rw [det3_swap12 a Q S]; linarith [(hC S hSP hSA hSQ).1])
        hQST'
      exact this
    obtain ⟨U, hUV, hUmin⟩ :=
      (P.filter (fun u => Dneg b T u < 0 ∧ 0 < Dneg T S u ∧ Dneg b Q u < 0)).exists_min_image
        (fun u => Dneg T b u)
        ⟨c, Finset.mem_filter.mpr ⟨hc,
          by simp only [Dneg]; rw [det3_swap23 b c T]; linarith [hBT.2.2], hcV,
          by simp only [Dneg]; rw [det3_swap23 b c Q]; linarith [hBQ.2.2]⟩⟩
    rw [Finset.mem_filter] at hUV
    obtain ⟨hUP, hU1, hU2, hU3⟩ := hUV
    refine ⟨Q, S, T, U, b, isHole5D_neg ?_⟩
    exact ori_neg.hole_case3 hnz' hb (conv5D_neg h) hin' hQP hSP hTP hUP
      (inAD_neg_iff.mpr hQA) (inAD_neg_iff.mpr hSA) (inAD_neg_iff.mpr hTA) hSQ hTQ hTS
      hsQ' hsT' hTmax'' hC' hQST' hU1 hU2 hU3
      (fun u hu h1 h2 h3 => hUmin u (Finset.mem_filter.mpr ⟨hu, h1, h2, h3⟩))

/- ===== from hole_two_in_A.lean ===== -/

/-
Worker W5 node file for the blueprint: node
`lem:hole_of_two_in_A` (Harborth's "`g(5) ≤ 12`" paragraph). The definitions and basic lemmas
are copied verbatim from the blueprint (nodes `lem:det3_basic`, `lem:conv5_rot`); the abstract
orientation `Ori` / `Dneg` machinery and `hole_case1` are copied from `work/hole_in_A.lean` (W4).

STATUS (2026-12-22, W5): the ORIGINAL frozen statement was false (exact nine-point
counterexample, `work/verify_cex.py`); the blueprint now has the ten-point statement
(`h10 : P.card = 10`), and this file proves it sorry-free (gate PASS).

Proof structure. `Q` is the nearer of the two `A_0`-points to `a b`, `S` the other; if `S` is
outside the cone at `Q`, W4's `hole_case1` (or its mirror) closes. In the cone the two further
points `w1 w2` are extracted from `|P| = 10` (`two_more`), each lies in one of `B_1 … B_4`
(`region_cover`, W2, copied), and every step is an instance of `Ori.quad_extend` (an empty convex
quadrilateral plus the nearest point beyond one of its edges is a hole): `H_1 = S Q a e` with a
point of `R_1` (`leafH1`), its mirror `H_2`, or, when a further point `p` lies inside `H_1`
(then `p ∈ B_4` and `S` is beyond `d e`), the hard leaf: the other point is in `B_3`
(`leafA`, quadrilateral `S p e d`) or in `B_4` (`leafB0`: `hole_case1` rotated to `e a`;
`leafBR`: `S Q a p`; `leafBL`: `S w p e`); the two remaining sign situations are impossible
(`subcase_i_false`, `subcase_ii_false`). All chirality-dependent lemmas are stated for an
abstract orientation `Ori D` and mirrored with `Ori.neg`; most sign facts were found by the
forward-chaining sign chaser and emitted as Lean by `work/twoA_tools/signchase.py`,
`gen_lean.py`.

No `sorry`, `native_decide`, or extra axioms in the proved lemmas.
-/

open EuclideanGeometry Topology

/- ### Copied verbatim from Blueprint.lean (`lem:det3_basic`) -/

/- ### Pentagons in sign language (copied verbatim) -/

/- Sign division helpers (copied; one more added). -/

/- ### An abstract orientation function

Everything below is proved for any `D` with the sign identities of `det3`; the mirror image of
a configuration is handled by `D = -det3` with the labels reversed. -/

namespace Ori

variable {D : ℝ² → ℝ² → ℝ² → ℝ} (hD : Ori D)

include hD

lemma rev (p q r : ℝ²) : D r q p = -D p q r := by
  rw [hD.swap12 q r p, hD.cyc p q r]

/-- Growing a hole from an empty convex quadrilateral: `v1 v2 v3 v4` counter-clockwise convex,
in `P`, with no point of `P` strictly inside; `U ∈ P` right of `v4 → v1`, left of `v3 → v4`,
left of `v1 → v2`, and nearest to the line `v4 v1` among such points of `P`. Then
`v1 v2 v3 v4 U` is a hole. (Every "`H` together with the nearest further point" step of
Harborth's two-point paragraph is an instance.) -/
lemma quad_extend {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {v1 v2 v3 v4 U : ℝ²} (h1 : v1 ∈ P) (h2 : v2 ∈ P) (h3 : v3 ∈ P) (h4 : v4 ∈ P) (hU : U ∈ P)
    (c123 : 0 < D v1 v2 v3) (c124 : 0 < D v1 v2 v4) (c134 : 0 < D v1 v3 v4)
    (c234 : 0 < D v2 v3 v4)
    (hemp : ∀ x ∈ P, ¬ (0 < D v1 v2 x ∧ 0 < D v2 v3 x ∧ 0 < D v3 v4 x ∧ 0 < D v4 v1 x))
    (hU1 : D v4 v1 U < 0) (hU2 : 0 < D v3 v4 U) (hU3 : 0 < D v1 v2 U)
    (hUmax : ∀ u ∈ P, D v4 v1 u < 0 → 0 < D v3 v4 u → 0 < D v1 v2 u →
      D v4 v1 u ≤ D v4 v1 U) :
    IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 U := by
  have c14U : 0 < D v1 v4 U := by rw [hD.swap12 v4 v1 U]; linarith
  -- `U` left of `v1 → v3`
  have c13U : 0 < D v1 v3 U := by
    have g := hD.gp v1 v2 v3 v4 U
    have p1 : 0 < D v1 v2 v3 * D v1 v4 U := mul_pos c123 c14U
    have p2 : 0 < D v1 v2 U * D v1 v3 v4 := mul_pos hU3 c134
    have : 0 < D v1 v2 v4 * D v1 v3 U := by linarith
    exact pos_of_mul_pos_pos c124 this
  -- `U` left of `v2 → v4`
  have c24U : 0 < D v2 v4 U := by
    have g := hD.gp v4 v1 v2 v3 U
    have e1 : D v4 v1 v2 = D v1 v2 v4 := hD.cyc' v1 v2 v4
    have e2 : D v4 v3 U = -D v3 v4 U := hD.swap12 v3 v4 U
    have e3 : D v4 v1 v3 = D v1 v3 v4 := hD.cyc' v1 v3 v4
    have e4 : D v4 v2 U = -D v2 v4 U := hD.swap12 v2 v4 U
    have e5 : D v4 v2 v3 = D v2 v3 v4 := hD.cyc' v2 v3 v4
    rw [e1, e2, e3, e4, e5] at g
    have p1 : D v1 v2 v4 * -D v3 v4 U < 0 := by
      rw [mul_neg]; exact neg_neg_of_pos (mul_pos c124 hU2)
    have p2 : D v4 v1 U * D v2 v3 v4 < 0 := mul_neg_of_neg_of_pos hU1 c234
    have : 0 < D v1 v3 v4 * D v2 v4 U := by linarith
    exact pos_of_mul_pos_pos c134 this
  -- `U` left of `v2 → v3`
  have c23U : 0 < D v2 v3 U := by
    have g := hD.gp v2 v3 v4 v1 U
    have e1 : D v2 v1 U = -D v1 v2 U := hD.swap12 v1 v2 U
    have e2 : D v2 v3 v1 = D v1 v2 v3 := hD.cyc v1 v2 v3
    have e3 : D v2 v4 v1 = D v1 v2 v4 := hD.cyc v1 v2 v4
    rw [e1, e2, e3] at g
    have p1 : D v2 v3 v4 * -D v1 v2 U < 0 := by
      rw [mul_neg]; exact neg_neg_of_pos (mul_pos c234 hU3)
    have p2 : 0 < D v1 v2 v3 * D v2 v4 U := mul_pos c123 c24U
    have : 0 < D v2 v3 U * D v1 v2 v4 := by linarith
    exact pos_of_mul_pos_pos' c124 this
  refine ⟨h1, h2, h3, h4, hU, ⟨c123, c124, hU3, c134, c13U, c14U, c234, c23U, c24U, hU2⟩, ?_⟩
  intro x hx hxin
  obtain ⟨j1, j2, j3, j4, j5⟩ := hxin
  have hx' : x ∈ P := by simpa using hx
  rcases lt_trichotomy (D v4 v1 x) 0 with hlt | heq | hgt
  · have hle := hUmax x hx' hlt j3 j1
    have h14x : 0 < D v1 v4 x := by rw [hD.swap12 v4 v1 x]; linarith
    have hU14 : 0 < D U v1 v4 := by rw [hD.cyc' v1 v4 U]; exact c14U
    have := hD.tri_gt (k := D v4 v1 U) hU14 j5 h14x j4 le_rfl
      (by rw [hD.self2]; exact hU1.le) (by rw [hD.self3]; exact hU1)
    linarith
  · have hxv4 : x ≠ v4 := by rintro rfl; rw [hD.self3] at j4; exact lt_irrefl _ j4
    have hxv1 : x ≠ v1 := by rintro rfl; rw [hD.self2] at j5; exact lt_irrefl _ j5
    have h41 : v4 ≠ v1 := by rintro rfl; rw [hD.self3] at c124; exact lt_irrefl _ c124
    exact hnz v4 h4 v1 h1 x hx' h41 hxv1.symm hxv4.symm heq
  · exact hemp x hx' ⟨j1, j2, j3, hgt⟩

/-- Cone case: with `Q ∈ B_0` and `S` in the cone at `Q` (right of `a → Q` and of `Q → b`),
the vertex `e` is right of `Q → S`; so `H_1 = S Q a e` is a convex quadrilateral. (The
`hQSe` step of W4's `claimL`.) -/
lemma e_right_QS {a b e Q S : ℝ²} (habe : 0 < D a b e) (heQ : D e a Q < 0) (hQ : D a b Q < 0)
    (hQS : D a Q S < 0) (hQbS : D Q b S < 0) : D Q S e < 0 := by
  have ad1 := hD.add e a b Q
  have c0 : D e a b = D a b e := hD.cyc' a b e
  have hQbe : 0 < D Q b e := by rw [hD.cyc' b e Q]; linarith
  have g := hD.gp Q a b S e
  have e1 : D Q a b = D a b Q := hD.cyc' a b Q
  have e2 : D Q a S = -D a Q S := by rw [hD.cyc' a S Q]; exact hD.swap23 a Q S
  have e3 : D Q a e = -D e a Q := by rw [hD.cyc' a e Q, hD.swap23 a Q e, hD.cyc e a Q]
  have p1 : 0 < D Q a S * D Q b e := by rw [e2]; exact mul_pos (by linarith) hQbe
  have p2 : D Q a e * D Q b S < 0 := by rw [e3]; exact mul_neg_of_pos_of_neg (by linarith) hQbS
  have : 0 < D Q a b * D Q S e := by linarith
  rw [e1] at this
  exact neg_of_mul_pos_neg hQ this

/-- The four orientations of the convex quadrilateral `H_1 = S Q a e` in the cone case. -/
lemma H1_convex {a b e Q S : ℝ²} (habe : 0 < D a b e) (heQ : D e a Q < 0) (heS : D e a S < 0)
    (hQ : D a b Q < 0) (hQS : D a Q S < 0) (hQbS : D Q b S < 0) :
    0 < D S Q a ∧ 0 < D S Q e ∧ 0 < D S a e ∧ 0 < D Q a e := by
  have h1 := hD.e_right_QS habe heQ hQ hQS hQbS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD.cyc a S Q, hD.swap23 a Q S]; linarith
  · rw [hD.swap12 Q S e]; linarith
  · rw [hD.cyc e S a, hD.swap23 e a S]; linarith
  · rw [hD.cyc e Q a, hD.swap23 e a Q]; linarith

/- ### Sign facts for the hard leaf (abstract orientation) -/

/-- A point of the wedge `a m b` (right of `a → m`, right of `m → b`) is left of `m → e`. -/
lemma left_me_of_wedge {a b e m Q : ℝ²} (heam : 0 < D e a m) (hebm : 0 < D e b m)
    (habm : 0 < D a b m) (hQ1 : D a m Q < 0) (hQ3 : D m b Q < 0) : 0 < D m e Q := by
  have g := hD.gp m e a b Q
  have e1 : D m e a = D e a m := hD.cyc' e a m
  have e2 : D m e b = D e b m := hD.cyc' e b m
  have e3 : D m a Q = -D a m Q := hD.swap12 a m Q
  have e4 : D m a b = D a b m := hD.cyc' a b m
  rw [e1, e2, e3, e4] at g
  have p1 : D e a m * D m b Q < 0 := mul_neg_of_pos_of_neg heam hQ3
  have p2 : 0 < D e b m * -D a m Q := mul_pos hebm (by linarith)
  have : 0 < D m e Q * D a b m := by linarith
  exact pos_of_mul_pos_pos' habm this

/-- A point right of `m → b` is not in the wedge `c m d` (uses `G_1` convex: `0 < D b d m`). -/
lemma not_wedge_cmd {b c d m p : ℝ²} (hbcm : 0 < D b c m) (hbdm : 0 < D b d m)
    (hcdm : 0 < D c d m) (hp : D m b p < 0) (h1 : D c m p < 0) (h2 : D m d p < 0) : False := by
  have g := hD.gp m b c d p
  have e1 : D m b c = D b c m := hD.cyc' b c m
  have e2 : D m b d = D b d m := hD.cyc' b d m
  have e3 : D m c p = -D c m p := hD.swap12 c m p
  have e4 : D m c d = D c d m := hD.cyc' c d m
  rw [e1, e2, e3, e4] at g
  have p1 : D b c m * D m d p < 0 := mul_neg_of_pos_of_neg hbcm h2
  have p2 : 0 < D b d m * -D c m p := mul_pos hbdm (by linarith)
  have p3 : D m b p * D c d m < 0 := mul_neg_of_neg_of_pos hp hcdm
  linarith

/-- If `Q` is beyond the line `d e`, so is every point of the cone at `Q`. -/
lemma beyond_of_cone {a b d e Q S : ℝ²} (hdea : 0 < D d e a) (hdeb : 0 < D d e b)
    (hQ : D a b Q < 0) (hS : D a b S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hdeQ : D d e Q < 0) : D d e S < 0 := by
  have t := hD.tri a Q b d e S
  have e1 : D a Q b = -D a b Q := hD.swap23 a b Q
  have e2 : D S Q b = D Q b S := (hD.cyc S Q b).symm
  have e3 : D a S b = -D a b S := hD.swap23 a b S
  rw [e1, e2, e3] at t
  have p1 : D Q b S * D d e a < 0 := mul_neg_of_neg_of_pos hc2 hdea
  have p2 : -D a b S * D d e Q < 0 := mul_neg_of_pos_of_neg (by linarith) hdeQ
  have p3 : D a Q S * D d e b < 0 := mul_neg_of_neg_of_pos hc1 hdeb
  have : -D a b Q * D d e S < 0 := by linarith
  exact neg_of_mul_neg_pos (by linarith) this

/-- No point is beyond all five edges of a convex pentagon. -/
lemma not_beyond_all {a b c d e S : ℝ²} (h1 : 0 < D a b c) (h4 : 0 < D a c d) (h6 : 0 < D a d e)
    (s1 : D a b S < 0) (s2 : D b c S < 0) (s3 : D c d S < 0) (s4 : D d e S < 0)
    (s5 : D e a S < 0) : False := by
  have k1 := hD.add a b c S
  have k2 := hD.add a c d S
  have k3 := hD.add a d e S
  have e1 : D c a S = -D a c S := hD.swap12 a c S
  have e2 : D d a S = -D a d S := hD.swap12 a d S
  rw [e1] at k1; rw [e2] at k2
  linarith

/-- A point inside the convex quadrilateral `S Q a e` (interior sign conditions), with
`D S a p ≠ 0`: an affine function negative (resp. nonpositive) at the vertices is negative
at `p`. Packaged for the two half-planes used below. -/
lemma H1_lt {a e Q S p u v : ℝ²} (hSQa : 0 < D S Q a) (hSae : 0 < D S a e)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (hne : D S a p ≠ 0) (hS : D u v S ≤ 0) (hQ : D u v Q ≤ 0) (ha : D u v a < 0)
    (he : D u v e ≤ 0) : D u v p < 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `p` in the triangle `S Q a`
    have h3 : 0 < D a S p := by rw [hD.swap12 S a p]; linarith
    exact hD.tri_lt (k := 0) hSQa p1 p2 h3 hS hQ ha
  · -- `p` in the triangle `e S a`
    have hpqr : 0 < D e S a := by rw [hD.cyc' S a e]; exact hSae
    exact hD.tri_lt (k := 0) hpqr p4 hgt p3 he hS ha

lemma H1_gt {a e Q S p u v : ℝ²} (hSQa : 0 < D S Q a) (hSae : 0 < D S a e)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (hne : D S a p ≠ 0) (hS : 0 ≤ D u v S) (hQ : 0 ≤ D u v Q) (ha : 0 < D u v a)
    (he : 0 ≤ D u v e) : 0 < D u v p := by
  have := hD.H1_lt (u := v) (v := u) hSQa hSae p1 p2 p3 p4 hne
    (by rw [hD.swap12 u v S]; linarith) (by rw [hD.swap12 u v Q]; linarith)
    (by rw [hD.swap12 u v a]; linarith) (by rw [hD.swap12 u v e]; linarith)
  rw [hD.swap12 u v p] at this
  linarith

/- ### Generated sign facts (signchase.py / gen_lean.py) -/

lemma inA0_of_left_aQ {a b c d e m Q S w : ℝ²} (h3 : 0 < D a b e) (i1 : 0 < D a b m) (qA1 : D a m Q < 0) (qA2 : D a b Q < 0) (qA3 : D m b Q < 0) (qB1 : D e a Q < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0) (hw1 : D Q S w < 0) (hw2 : 0 < D a Q w) (hw3 : D e a w < 0) :
    D a m w < 0 ∧ D a b w < 0 ∧ D m b w < 0 := by
  have k_abm : 0 < D a b m := i1
  have k_Qaw : D Q a w < 0 := by have h := hw2; rw [hD.swap12 Q a w] at h; linarith
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_abe : 0 < D a b e := h3
  have k_aew : 0 < D a e w := by have h := hw3; rw [hD.swap12 a e w] at h; linarith
  have k_Qae : 0 < D Q a e := by have h := qB1; rw [hD.rev Q a e] at h; linarith
  have k_abw : D a b w < 0 := by
    have g := hD.gp a b e Q w
    rw [hD.swap12 Q a w, hD.cyc Q a b, hD.cyc Q a e] at g
    have p0 : 0 < D a b e * -D Q a w := mul_pos (by linarith) (by linarith)
    have p1 : D Q a b * D a e w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : D a b w * D Q a e < 0 := by linarith
    have r := neg_of_mul_neg_pos' (by linarith) q
    linarith
  have k_Qam : D Q a m < 0 := by have h := qA1; rw [hD.cyc Q a m] at h; linarith
  have k_amw : D a m w < 0 := by
    have g := hD.gp a b m Q w
    rw [hD.swap12 Q a w, hD.cyc Q a b, hD.cyc Q a m] at g
    have p0 : 0 < D a b m * -D Q a w := mul_pos (by linarith) (by linarith)
    have p2 : 0 < D a b w * D Q a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : 0 < D Q a b * D a m w := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_QSw : D Q S w < 0 := hw1
  have k_QSa : D Q S a < 0 := by have h := hc1; rw [hD.cyc' Q S a] at h; linarith
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_Qbw : 0 < D Q b w := by
    have g := hD.gp Q a b S w
    rw [hD.swap23 Q S a, hD.swap23 Q S b] at g
    have p0 : 0 < D Q a b * D Q S w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < D Q a w * -D Q S b := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : 0 < -D Q S a * D Q b w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  have k_Qbm : 0 < D Q b m := by have h := qA3; rw [hD.rev Q b m] at h; linarith
  have k_bmw : 0 < D b m w := by
    have g := hD.gp b a m Q w
    rw [hD.swap12 a b m, hD.swap12 Q b w, hD.rev Q a b, hD.swap12 a b w, hD.cyc Q b m] at g
    have p0 : 0 < -D a b m * -D Q b w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < -D a b w * D Q b m := mul_pos (by linarith) (by linarith)
    have q : 0 < -D Q a b * D b m w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  exact ⟨k_amw, k_abw, (by rw [hD.swap12 b m w]; linarith)⟩

lemma B3_right_QS {a b c d e m Q S w : ℝ²} (h1 : 0 < D a b c) (h4 : 0 < D a c d) (h5 : 0 < D a c e) (h6 : 0 < D a d e) (qA2 : D a b Q < 0) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0) (w2 : D d e w < 0) (w4 : D c d w < 0) (w5 : D e a w < 0) :
    D Q S w < 0 := by
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_QSa : D Q S a < 0 := by have h := hc1; rw [hD.cyc' Q S a] at h; linarith
  have k_acd : 0 < D a c d := h4
  have k_cdw : D c d w < 0 := w4
  have k_dew : D d e w < 0 := w2
  have k_aew : 0 < D a e w := by have h := w5; rw [hD.swap12 a e w] at h; linarith
  have k_ade : 0 < D a d e := h6
  have k_adw : 0 < D a d w := by
    have g := hD.add a d e w
    rw [hD.swap12 a e w] at g
    linarith
  have k_acw : 0 < D a c w := by
    have g := hD.add a d w c
    rw [hD.swap23 a c d, hD.cyc c d w, hD.cyc' a c w] at g
    linarith
  have k_ace : 0 < D a c e := h5
  have k_Qbc : D Q b c < 0 := by have h := qB2; rw [hD.cyc Q b c] at h; linarith
  have k_abc : 0 < D a b c := h1
  have k_Qac : D Q a c < 0 := by
    have g := hD.add a b c Q
    rw [hD.cyc Q a b, hD.cyc Q b c, hD.rev Q a c] at g
    linarith
  have k_Qae : 0 < D Q a e := by have h := qB1; rw [hD.rev Q a e] at h; linarith
  have k_Qaw : 0 < D Q a w := by
    have g := hD.gp a c e Q w
    rw [hD.swap12 Q a w, hD.cyc Q a c, hD.cyc Q a e] at g
    have p1 : D Q a c * D a e w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a c w * D Q a e := mul_pos (by linarith) (by linarith)
    have q : D a c e * -D Q a w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Qcw : 0 < D Q c w := by
    have g := hD.add a c Q w
    rw [hD.swap12 Q c w, hD.cyc Q a c] at g
    linarith
  have k_Qbw : 0 < D Q b w := by
    have g := hD.gp Q a b c w
    have p0 : D Q a b * D Q c w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : D Q a w * D Q b c < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : D Q a c * D Q b w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_QSw : D Q S w < 0 := by
    have g := hD.gp Q a b S w
    rw [hD.swap23 Q S a, hD.swap23 Q S b] at g
    have p1 : 0 < -D Q S a * D Q b w := mul_pos (by linarith) (by linarith)
    have p2 : D Q a w * -D Q S b < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : 0 < D Q a b * D Q S w := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  exact k_QSw

lemma Sde_of_H1 {a b c d e m Q S p : ℝ²} (h6 : 0 < D a d e) (sB1 : D e a S < 0) (p3 : 0 < D a e p) (p4 : 0 < D e S p) (p7 : D d e p < 0) :
    D d e S < 0 := by
  have k_ade : 0 < D a d e := h6
  have k_Sep : D S e p < 0 := by have h := p4; rw [hD.swap12 S e p] at h; linarith
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_dep : D d e p < 0 := p7
  have k_aep : 0 < D a e p := p3
  have k_Sde : D S d e < 0 := by
    have g := hD.gp e a d S p
    rw [hD.cyc' a d e, hD.swap12 S e p, hD.rev S a e, hD.swap12 d e p, hD.swap12 a e p, hD.rev S d e] at g
    have p0 : 0 < D a d e * -D S e p := mul_pos (by linarith) (by linarith)
    have p1 : -D S a e * -D d e p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : -D a e p * -D S d e < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  exact (by rw [hD.cyc S d e]; linarith)

lemma leafA_signs {a b c d e m Q S p w : ℝ²} (h1 : 0 < D a b c) (h4 : 0 < D a c d) (h6 : 0 < D a d e) (i1 : 0 < D a b m) (sA1 : D a m S < 0) (sA2 : D a b S < 0) (sB1 : D e a S < 0) (sB2 : D b c S < 0) (p1 : 0 < D S Q p) (p4 : 0 < D e S p) (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0) (hSde : D d e S < 0) (w2 : D d e w < 0) (w4 : D c d w < 0) (w5 : D e a w < 0) :
    0 < D S p d ∧ D d S w < 0 ∧ 0 < D S p w ∧ 0 < D e d w ∧ 0 < D S e d ∧ 0 < D p e d ∧ D S p Q < 0 := by
  have k_Sde : D S d e < 0 := by have h := hSde; rw [hD.cyc S d e] at h; linarith
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_ade : 0 < D a d e := h6
  have k_Sad : 0 < D S a d := by
    have g := hD.add a d e S
    rw [hD.cyc S a d, hD.cyc S d e, hD.rev S a e] at g
    linarith
  have k_Sep : D S e p < 0 := by have h := p4; rw [hD.swap12 S e p] at h; linarith
  have k_abm : 0 < D a b m := i1
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_amp : 0 < D a m p := by have h := p6; rw [hD.swap12 a m p] at h; linarith
  have k_abp : D a b p < 0 := p8
  have k_Sam : D S a m < 0 := by have h := sA1; rw [hD.cyc S a m] at h; linarith
  have k_Sap : 0 < D S a p := by
    have g := hD.gp a b m S p
    rw [hD.swap12 S a p, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b p * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a p < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Sdp : D S d p < 0 := by
    have g := hD.gp S a d e p
    have p0 : D S a d * D S e p < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : D S a p * D S d e < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : D S a e * D S d p < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_acd : 0 < D a c d := h4
  have k_cdw : D c d w < 0 := w4
  have k_dew : D d e w < 0 := w2
  have k_aew : 0 < D a e w := by have h := w5; rw [hD.swap12 a e w] at h; linarith
  have k_adw : 0 < D a d w := by
    have g := hD.add a d e w
    rw [hD.swap12 a e w] at g
    linarith
  have k_Sbc : D S b c < 0 := by have h := sB2; rw [hD.cyc S b c] at h; linarith
  have k_abc : 0 < D a b c := h1
  have k_Sac : D S a c < 0 := by
    have g := hD.add a b c S
    rw [hD.cyc S a b, hD.cyc S b c, hD.rev S a c] at g
    linarith
  have k_Scd : 0 < D S c d := by
    have g := hD.add a d S c
    rw [hD.swap23 a c d, hD.cyc' S c d, hD.cyc S a d] at g
    linarith
  have k_Sdw : 0 < D S d w := by
    have g := hD.gp d a c S w
    rw [hD.cyc' a c d, hD.swap12 S d w, hD.rev S a d, hD.swap12 c d w, hD.swap12 a d w, hD.rev S c d] at g
    have p1 : -D S a d * -D c d w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < -D a d w * -D S c d := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a c d * -D S d w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_acw : 0 < D a c w := by
    have g := hD.add a d w c
    rw [hD.swap23 a c d, hD.cyc c d w, hD.cyc' a c w] at g
    linarith
  have k_Saw : 0 < D S a w := by
    have g := hD.gp a c d S w
    rw [hD.swap12 S a w, hD.cyc S a c, hD.cyc S a d] at g
    have p1 : D S a c * D a d w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a c w * D S a d := mul_pos (by linarith) (by linarith)
    have q : D a c d * -D S a w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Spw : 0 < D S p w := by
    have g := hD.gp S a d p w
    have p1 : 0 < D S a p * D S d w := mul_pos (by linarith) (by linarith)
    have p2 : D S a w * D S d p < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : 0 < D S a d * D S p w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  have k_dep : D d e p < 0 := p7
  have k_QSp : D Q S p < 0 := by have h := p1; rw [hD.swap12 Q S p] at h; linarith
  exact ⟨(by rw [hD.swap23 S d p]; linarith), (by rw [hD.swap12 S d w]; linarith), k_Spw, (by rw [hD.swap12 d e w]; linarith), (by rw [hD.swap23 S d e]; linarith), (by rw [hD.rev d e p]; linarith), (by rw [hD.cyc Q S p]; linarith)⟩

lemma H1_not_bcdm {a b c d e m Q S p : ℝ²} (h5 : 0 < D a c e) (h6 : 0 < D a d e) (i5 : 0 < D e a m) (hc2 : D Q b S < 0) :
    D S Q b < 0 ∧ D a e c < 0 ∧ D a e d < 0 ∧ D a e m < 0 := by
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_ace : 0 < D a c e := h5
  have k_ade : 0 < D a d e := h6
  have k_aem : D a e m < 0 := by have h := i5; rw [hD.swap12 a e m] at h; linarith
  exact ⟨(by rw [hD.swap12 Q S b]; linarith), (by rw [hD.swap23 a c e]; linarith), (by rw [hD.swap23 a d e]; linarith), k_aem⟩

lemma H2_not_adem {a b c d e m Q S : ℝ²} (h1 : 0 < D a b c) (h7 : 0 < D b c d) (h8 : 0 < D b c e) (i2 : 0 < D b c m) (qA2 : D a b Q < 0) (qB2 : D b c Q < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0) :
    D Q S a < 0 ∧ D c b d < 0 ∧ D c b e < 0 ∧ D c b m < 0 ∧ 0 < D Q S c ∧ 0 < D S c b ∧ 0 < D c b Q ∧ 0 < D b Q S := by
  have k_QSa : D Q S a < 0 := by have h := hc1; rw [hD.cyc' Q S a] at h; linarith
  have k_bcd : 0 < D b c d := h7
  have k_bce : 0 < D b c e := h8
  have k_bcm : 0 < D b c m := i2
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_Qbc : D Q b c < 0 := by have h := qB2; rw [hD.cyc Q b c] at h; linarith
  have k_abc : 0 < D a b c := h1
  have k_Qac : D Q a c < 0 := by
    have g := hD.add a b c Q
    rw [hD.cyc Q a b, hD.cyc Q b c, hD.rev Q a c] at g
    linarith
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_QSc : 0 < D Q S c := by
    have g := hD.gp Q a b c S
    rw [hD.swap23 Q S c, hD.swap23 Q S b, hD.swap23 Q S a] at g
    have p1 : 0 < D Q a c * -D Q S b := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : -D Q S a * D Q b c < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : 0 < D Q a b * -D Q S c := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_Sbc : D S b c < 0 := by have h := sB2; rw [hD.cyc S b c] at h; linarith
  exact ⟨k_QSa, (by rw [hD.swap12 b c d]; linarith), (by rw [hD.swap12 b c e]; linarith), (by rw [hD.swap12 b c m]; linarith), k_QSc, (by rw [hD.swap23 S b c]; linarith), (by rw [hD.rev Q b c]; linarith), (by rw [hD.cyc' Q S b]; linarith)⟩

lemma B1_right_QS_facts {a b c d e m Q S w : ℝ²} (h1 : 0 < D a b c) (h2 : 0 < D a b d) (h3 : 0 < D a b e) (h4 : 0 < D a c d) (h6 : 0 < D a d e) (h7 : 0 < D b c d) (h9 : 0 < D b d e) (i1 : 0 < D a b m) (qA2 : D a b Q < 0) (qA3 : D m b Q < 0) (qB1 : D e a Q < 0) (sA2 : D a b S < 0) (sA3 : D m b S < 0) (sB1 : D e a S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0) (w1 : D b m w < 0) (w2 : D b c w < 0) (w4 : D a b w < 0) (w5 : D c d w < 0) (hz : D Q S w < 0) :
    D e a w < 0 ∧ D e S w < 0 ∧ 0 < D d e S := by
  have k_abe : 0 < D a b e := h3
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_QSw : D Q S w < 0 := hz
  have k_QSa : D Q S a < 0 := by have h := hc1; rw [hD.cyc' Q S a] at h; linarith
  have k_abm : 0 < D a b m := i1
  have k_bmw : D b m w < 0 := w1
  have k_abw : D a b w < 0 := w4
  have k_Qbm : 0 < D Q b m := by have h := qA3; rw [hD.rev Q b m] at h; linarith
  have k_Qbw : D Q b w < 0 := by
    have g := hD.gp b a m Q w
    rw [hD.swap12 a b m, hD.swap12 Q b w, hD.rev Q a b, hD.swap12 a b w, hD.cyc Q b m] at g
    have p1 : -D Q a b * D b m w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : 0 < -D a b w * D Q b m := mul_pos (by linarith) (by linarith)
    have q : -D a b m * -D Q b w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_Qaw : 0 < D Q a w := by
    have g := hD.gp Q a b S w
    rw [hD.swap23 Q S a, hD.swap23 Q S b] at g
    have p0 : 0 < D Q a b * D Q S w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p1 : -D Q S a * D Q b w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : D Q a w * -D Q S b < 0 := by linarith
    have r := pos_of_mul_neg_neg' (by linarith) q
    linarith
  have k_Qae : 0 < D Q a e := by have h := qB1; rw [hD.rev Q a e] at h; linarith
  have k_aew : 0 < D a e w := by
    have g := hD.gp a b e Q w
    rw [hD.swap12 Q a w, hD.cyc Q a b, hD.cyc Q a e] at g
    have p0 : D a b e * -D Q a w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : D a b w * D Q a e < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : D Q a b * D a e w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_Sbm : 0 < D S b m := by have h := sA3; rw [hD.rev S b m] at h; linarith
  have k_Sbw : D S b w < 0 := by
    have g := hD.gp b a m S w
    rw [hD.swap12 a b m, hD.swap12 S b w, hD.rev S a b, hD.swap12 a b w, hD.cyc S b m] at g
    have p1 : -D S a b * D b m w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : 0 < -D a b w * D S b m := mul_pos (by linarith) (by linarith)
    have q : -D a b m * -D S b w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_Saw : 0 < D S a w := by
    have g := hD.gp S a b Q w
    rw [hD.swap12 Q S w, hD.cyc Q S a, hD.cyc Q S b] at g
    have p0 : D S a b * -D Q S w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p1 : 0 < D Q S a * D S b w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : 0 < D S a w * D Q S b := by linarith
    have r := pos_of_mul_pos_pos' (by linarith) q
    linarith
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_Sbe : 0 < D S b e := by
    have g := hD.add a b e S
    rw [hD.cyc S a b, hD.cyc S b e, hD.rev S a e] at g
    linarith
  have k_Sew : 0 < D S e w := by
    have g := hD.gp S a b w e
    rw [hD.swap23 S e w] at g
    have p1 : 0 < D S a w * D S b e := mul_pos (by linarith) (by linarith)
    have p2 : D S a e * D S b w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : 0 < D S a b * -D S e w := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_ade : 0 < D a d e := h6
  have k_bcw : D b c w < 0 := w2
  have k_abc : 0 < D a b c := h1
  have k_acw : D a c w < 0 := by
    have g := hD.add a b c w
    rw [hD.swap12 a c w] at g
    linarith
  have k_cdw : D c d w < 0 := w5
  have k_acd : 0 < D a c d := h4
  have k_adw : D a d w < 0 := by
    have g := hD.add a c d w
    rw [hD.swap12 a d w] at g
    linarith
  have k_bcd : 0 < D b c d := h7
  have k_bdw : D b d w < 0 := by
    have g := hD.add b c d w
    rw [hD.swap12 b d w] at g
    linarith
  have k_Sdw : D S d w < 0 := by
    have g := hD.gp w a b d S
    rw [hD.cyc' a b w, hD.rev S d w, hD.cyc' a d w, hD.rev S b w, hD.rev S a w, hD.cyc' b d w] at g
    have p1 : D a d w * -D S b w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < -D S a w * D b d w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b w * -D S d w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_abd : 0 < D a b d := h2
  have k_Sad : D S a d < 0 := by
    have g := hD.gp a b d S w
    rw [hD.swap12 S a w, hD.cyc S a b, hD.cyc S a d] at g
    have p0 : D a b d * -D S a w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p1 : 0 < D S a b * D a d w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : 0 < D a b w * D S a d := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_bde : 0 < D b d e := h9
  have k_Qbe : 0 < D Q b e := by
    have g := hD.add a b e Q
    rw [hD.cyc Q a b, hD.cyc Q b e, hD.rev Q a e] at g
    linarith
  have k_Qew : 0 < D Q e w := by
    have g := hD.gp Q a b w e
    rw [hD.swap23 Q e w] at g
    have p1 : 0 < D Q a w * D Q b e := mul_pos (by linarith) (by linarith)
    have p2 : D Q a e * D Q b w < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : 0 < D Q a b * -D Q e w := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_bew : 0 < D b e w := by
    have g := hD.add b e Q w
    rw [hD.swap12 Q e w, hD.cyc Q b e] at g
    linarith
  have k_dew : 0 < D d e w := by
    have g := hD.add b e w d
    rw [hD.swap23 b d e, hD.cyc d e w, hD.cyc' b d w] at g
    linarith
  have k_Sde : 0 < D S d e := by
    have g := hD.gp d a e S w
    rw [hD.swap12 a d e, hD.swap12 S d w, hD.rev S a d, hD.swap12 a d w, hD.cyc S d e] at g
    have p0 : -D a d e * -D S d w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p1 : 0 < -D S a d * D d e w := mul_pos (by linarith) (by linarith)
    have q : 0 < -D a d w * D S d e := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  exact ⟨(by rw [hD.swap12 a e w]; linarith), (by rw [hD.swap12 S e w]; linarith), (by rw [hD.cyc S d e]; linarith)⟩

lemma B4_left_QS_facts {a b c d e m Q S w : ℝ²} (h1 : 0 < D a b c) (h4 : 0 < D a c d) (h6 : 0 < D a d e) (i1 : 0 < D a b m) (qA1 : D a m Q < 0) (qA2 : D a b Q < 0) (qB2 : D b c Q < 0) (sA1 : D a m S < 0) (sA2 : D a b S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0) (w2 : D e a w < 0) (w3 : D m a w < 0) (w4 : D d e w < 0) (w5 : D a b w < 0) (hz : 0 < D Q S w) :
    D b c w < 0 ∧ 0 < D c d S := by
  have k_abc : 0 < D a b c := h1
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_QSw : 0 < D Q S w := hz
  have k_QSa : D Q S a < 0 := by have h := hc1; rw [hD.cyc' Q S a] at h; linarith
  have k_abm : 0 < D a b m := i1
  have k_amw : 0 < D a m w := by have h := w3; rw [hD.swap12 a m w] at h; linarith
  have k_abw : D a b w < 0 := w5
  have k_Qam : D Q a m < 0 := by have h := qA1; rw [hD.cyc Q a m] at h; linarith
  have k_Qaw : 0 < D Q a w := by
    have g := hD.gp a b m Q w
    rw [hD.swap12 Q a w, hD.cyc Q a b, hD.cyc Q a m] at g
    have p1 : D Q a b * D a m w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b w * D Q a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D Q a w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_Qbw : D Q b w < 0 := by
    have g := hD.gp Q a b S w
    rw [hD.swap23 Q S a, hD.swap23 Q S b] at g
    have p0 : D Q a b * D Q S w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : D Q a w * -D Q S b < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : -D Q S a * D Q b w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Qbc : D Q b c < 0 := by have h := qB2; rw [hD.cyc Q b c] at h; linarith
  have k_bcw : D b c w < 0 := by
    have g := hD.gp b a c Q w
    rw [hD.swap12 a b c, hD.swap12 Q b w, hD.rev Q a b, hD.swap12 a b w, hD.cyc Q b c] at g
    have p0 : -D a b c * -D Q b w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : -D a b w * D Q b c < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : -D Q a b * D b c w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_acd : 0 < D a c d := h4
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_Sam : D S a m < 0 := by have h := sA1; rw [hD.cyc S a m] at h; linarith
  have k_Saw : 0 < D S a w := by
    have g := hD.gp a b m S w
    rw [hD.swap12 S a w, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b w * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Sbc : D S b c < 0 := by have h := sB2; rw [hD.cyc S b c] at h; linarith
  have k_Sac : D S a c < 0 := by
    have g := hD.add a b c S
    rw [hD.cyc S a b, hD.cyc S b c, hD.rev S a c] at g
    linarith
  have k_Sbw : D S b w < 0 := by
    have g := hD.gp S a b Q w
    rw [hD.swap12 Q S w, hD.cyc Q S a, hD.cyc Q S b] at g
    have p0 : 0 < D S a b * -D Q S w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < D S a w * D Q S b := mul_pos (by linarith) (by linarith)
    have q : 0 < D Q S a * D S b w := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_Scw : D S c w < 0 := by
    have g := hD.gp S a b w c
    rw [hD.swap23 S c w] at g
    have p1 : D S a w * D S b c < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : 0 < D S a c * D S b w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D S a b * -D S c w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_dew : D d e w < 0 := w4
  have k_aew : 0 < D a e w := by have h := w2; rw [hD.swap12 a e w] at h; linarith
  have k_ade : 0 < D a d e := h6
  have k_adw : 0 < D a d w := by
    have g := hD.add a d e w
    rw [hD.swap12 a e w] at g
    linarith
  have k_Qac : D Q a c < 0 := by
    have g := hD.add a b c Q
    rw [hD.cyc Q a b, hD.cyc Q b c, hD.rev Q a c] at g
    linarith
  have k_Qcw : D Q c w < 0 := by
    have g := hD.gp Q a b w c
    rw [hD.swap23 Q c w] at g
    have p1 : D Q a w * D Q b c < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : 0 < D Q a c * D Q b w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D Q a b * -D Q c w < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_acw : D a c w < 0 := by
    have g := hD.add a c Q w
    rw [hD.swap12 Q c w, hD.cyc Q a c] at g
    linarith
  have k_cdw : 0 < D c d w := by
    have g := hD.add a c w d
    rw [hD.swap23 c d w, hD.cyc' a d w] at g
    linarith
  have k_Scd : 0 < D S c d := by
    have g := hD.gp c a d S w
    rw [hD.swap12 a c d, hD.swap12 S c w, hD.rev S a c, hD.swap12 a c w, hD.cyc S c d] at g
    have p0 : -D a c d * -D S c w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p1 : 0 < -D S a c * D c d w := mul_pos (by linarith) (by linarith)
    have q : 0 < -D a c w * D S c d := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  exact ⟨k_bcw, (by rw [hD.cyc S c d]; linarith)⟩

lemma leafBR_signs {a b c d e m Q S p w : ℝ²} (h1 : 0 < D a b c) (h6 : 0 < D a d e) (i1 : 0 < D a b m) (qA2 : D a b Q < 0) (qB2 : D b c Q < 0) (sA1 : D a m S < 0) (sA2 : D a b S < 0) (p3 : 0 < D a e p) (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0) (c2 : D p a w < 0) :
    0 < D S a p ∧ 0 < D a p w ∧ D a p d < 0 ∧ D Q a c < 0 := by
  have k_abm : 0 < D a b m := i1
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_amp : 0 < D a m p := by have h := p6; rw [hD.swap12 a m p] at h; linarith
  have k_abp : D a b p < 0 := p8
  have k_Sam : D S a m < 0 := by have h := sA1; rw [hD.cyc S a m] at h; linarith
  have k_Sap : 0 < D S a p := by
    have g := hD.gp a b m S p
    rw [hD.swap12 S a p, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b p * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a p < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_apw : 0 < D a p w := by have h := c2; rw [hD.swap12 a p w] at h; linarith
  have k_dep : D d e p < 0 := p7
  have k_aep : 0 < D a e p := p3
  have k_ade : 0 < D a d e := h6
  have k_adp : 0 < D a d p := by
    have g := hD.add a d e p
    rw [hD.swap12 a e p] at g
    linarith
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_Qbc : D Q b c < 0 := by have h := qB2; rw [hD.cyc Q b c] at h; linarith
  have k_abc : 0 < D a b c := h1
  have k_Qac : D Q a c < 0 := by
    have g := hD.add a b c Q
    rw [hD.cyc Q a b, hD.cyc Q b c, hD.rev Q a c] at g
    linarith
  exact ⟨k_Sap, k_apw, (by rw [hD.swap23 a d p]; linarith), k_Qac⟩

lemma H1_in_A4_signs {a b c d e m Q S p : ℝ²} (p3 : 0 < D a e p) (q2 : 0 < D m e p) :
    D e m p < 0 ∧ D e a p < 0 := by
  have k_emp : D e m p < 0 := by have h := q2; rw [hD.swap12 e m p] at h; linarith
  have k_aep : 0 < D a e p := p3
  exact ⟨k_emp, (by rw [hD.swap12 a e p]; linarith)⟩

lemma H1_bside_inA0 {a b c d e m Q S p : ℝ²} (h3 : 0 < D a b e) (i1 : 0 < D a b m) (i5 : 0 < D e a m) (qA2 : D a b Q < 0) (qB1 : D e a Q < 0) (sA2 : D a b S < 0) (sA3 : D m b S < 0) (sB1 : D e a S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0) (p1 : 0 < D S Q p) (p3 : 0 < D a e p) (p4 : 0 < D e S p) (q0 : D a m p < 0) :
    D a b p < 0 ∧ D m b p < 0 := by
  have k_abe : 0 < D a b e := h3
  have k_amp : D a m p < 0 := q0
  have k_abm : 0 < D a b m := i1
  have k_aep : 0 < D a e p := p3
  have k_aem : D a e m < 0 := by have h := i5; rw [hD.swap12 a e m] at h; linarith
  have k_abp : D a b p < 0 := by
    have g := hD.gp a b e m p
    have p0 : D a b e * D a m p < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p1 : 0 < D a b m * D a e p := mul_pos (by linarith) (by linarith)
    have q : 0 < D a b p * D a e m := by linarith
    have r := neg_of_mul_pos_neg' (by linarith) q
    linarith
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_Sbe : 0 < D S b e := by
    have g := hD.add a b e S
    rw [hD.cyc S a b, hD.cyc S b e, hD.rev S a e] at g
    linarith
  have k_QSp : D Q S p < 0 := by have h := p1; rw [hD.swap12 Q S p] at h; linarith
  have k_QSb : 0 < D Q S b := by have h := hc2; rw [hD.swap23 Q S b] at h; linarith
  have k_Sep : D S e p < 0 := by have h := p4; rw [hD.swap12 S e p] at h; linarith
  have k_Qab : D Q a b < 0 := by have h := qA2; rw [hD.cyc Q a b] at h; linarith
  have k_Qae : 0 < D Q a e := by have h := qB1; rw [hD.rev Q a e] at h; linarith
  have k_QSa : D Q S a < 0 := by have h := hc1; rw [hD.cyc' Q S a] at h; linarith
  have k_Qbe : 0 < D Q b e := by
    have g := hD.add a b e Q
    rw [hD.cyc Q a b, hD.cyc Q b e, hD.rev Q a e] at g
    linarith
  have k_QSe : D Q S e < 0 := by
    have g := hD.gp Q a b e S
    rw [hD.swap23 Q S e, hD.swap23 Q S b, hD.swap23 Q S a] at g
    have p1 : D Q a e * -D Q S b < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have p2 : 0 < -D Q S a * D Q b e := mul_pos (by linarith) (by linarith)
    have q : D Q a b * -D Q S e < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_Sbp : 0 < D S b p := by
    have g := hD.gp S b e Q p
    rw [hD.swap12 Q S p, hD.cyc Q S b, hD.cyc Q S e] at g
    have p0 : 0 < D S b e * -D Q S p := mul_pos (by linarith) (by linarith)
    have p1 : D Q S b * D S e p < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : D S b p * D Q S e < 0 := by linarith
    have r := pos_of_mul_neg_neg' (by linarith) q
    linarith
  have k_Sbm : 0 < D S b m := by have h := sA3; rw [hD.rev S b m] at h; linarith
  have k_bmp : 0 < D b m p := by
    have g := hD.gp b a m S p
    rw [hD.swap12 a b m, hD.swap12 S b p, hD.rev S a b, hD.swap12 a b p, hD.cyc S b m] at g
    have p0 : 0 < -D a b m * -D S b p := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < -D a b p * D S b m := mul_pos (by linarith) (by linarith)
    have q : 0 < -D S a b * D b m p := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  exact ⟨k_abp, (by rw [hD.swap12 b m p]; linarith)⟩

/-- The mirror of an orientation function is an orientation function. -/
lemma neg : Ori (fun p q r => -D p q r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q r; rw [hD.swap12 p q r]
  · intro p q r; rw [hD.swap23 p q r]
  · intro p q r; rw [hD.cyc p q r]
  · intro p q r; rw [hD.cyc' p q r]
  · intro p r; rw [hD.self1]; ring
  · intro p q; rw [hD.self2]; ring
  · intro p q; rw [hD.self3]; ring
  · intro a b c x; linear_combination -(hD.add a b c x)
  · intro x a b c d; linear_combination hD.gp x a b c d
  · intro p q r u v x; linear_combination hD.tri p q r u v x

/- ### Covering: a further point right of `Q → S` is inside `H_1` or in `R_1` -/

/-- The regions `B_1, B_2, B_3, B_4` in sign form. -/
def InBsD (D : ℝ² → ℝ² → ℝ² → ℝ) (a b c d e m w : ℝ²) : Prop :=
  (InAD D b c m w ∧ D a b w < 0 ∧ D c d w < 0) ∨ (InAD D c d m w ∧ D b c w < 0 ∧ D d e w < 0) ∨
    (InAD D d e m w ∧ D c d w < 0 ∧ D e a w < 0) ∨ (InAD D e a m w ∧ D d e w < 0 ∧ D a b w < 0)

/-- A further point `w` right of `Q → S` in one of `B_1, B_3, B_4` (`B_2` is impossible) lies
inside `H_1 = S Q a e` or in `R_1` (right of `e → S`, beyond `e a`, left of `S → Q`). -/
lemma cover_right {a b c d e m Q S w : ℝ²}
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (g1 : 0 < D a c m) (g2 : 0 < D b d m) (g3 : 0 < D c e m) (g4 : 0 < D d a m) (g5 : 0 < D e b m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hreg : InBsD D a b c d e m w) (hQSw : D Q S w < 0) (hne1 : D e S w ≠ 0)
    (hne2 : D Q a w ≠ 0) :
    (0 < D S Q w ∧ 0 < D Q a w ∧ 0 < D a e w ∧ 0 < D e S w) ∨
      (D e S w < 0 ∧ 0 < D a e w ∧ 0 < D S Q w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  have hSQw : 0 < D S Q w := by rw [hD.swap12 Q S w]; linarith
  -- a point of `A_0` is excluded by its region
  have key : D e a w < 0 → (0 < D S Q w ∧ 0 < D Q a w ∧ 0 < D a e w ∧ 0 < D e S w) ∨
      (D e S w < 0 ∧ 0 < D a e w ∧ 0 < D S Q w) ∨ (D a m w < 0 ∧ D a b w < 0 ∧ D m b w < 0) := by
    intro heaw
    have haew : 0 < D a e w := by rw [hD.swap12 e a w]; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact Or.inr (Or.inl ⟨hlt, haew, hSQw⟩)
    rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
    · have haQw : 0 < D a Q w := by rw [hD.swap12 Q a w]; linarith
      exact Or.inr (Or.inr (hD.inA0_of_left_aQ (c := c) (d := d) h3 i1 qA1 qA2 qA3 qB1 hc1 hc2 hQSw
        haQw heaw))
    · exact Or.inl ⟨hSQw, hgt2, haew, hgt⟩
  rcases hreg with ⟨⟨r1, r2, r3⟩, r4, r5⟩ | ⟨⟨r1, r2, r3⟩, r4, r5⟩ | ⟨⟨r1, r2, r3⟩, r4, r5⟩ |
      ⟨⟨r1, r2, r3⟩, r4, r5⟩
  · -- `B_1`: right of `Q → S` forces beyond `e a` and right of `e → S`
    obtain ⟨heaw, heSw, -⟩ := hD.B1_right_QS_facts h1 h2 h3 h4 h6 h7 h9 i1 qA2 qA3 qB1 sA2 sA3
      sB1 hc1 hc2 r1 r2 r4 r5 hQSw
    exact Or.inr ⟨heSw, by rw [hD.swap12 e a w]; linarith, hSQw⟩
  · -- `B_2` is left of `Q → S`: mirror of `B3_right_QS`
    exfalso
    have := hD.neg.B3_right_QS (a := b) (b := a) (c := e) (d := d) (e := c) (m := m) (Q := Q)
      (S := S) (w := w)
      (by show 0 < -D b a e; rw [hD.swap12 a b e]; linarith)
      (by show 0 < -D b e d; rw [hD.swap23 b d e]; linarith)
      (by show 0 < -D b e c; rw [hD.swap23 b c e]; linarith)
      (by show 0 < -D b d c; rw [hD.swap23 b c d]; linarith)
      (by show -D b a Q < 0; rw [hD.swap12 a b Q]; linarith)
      (by show -D c b Q < 0; rw [hD.swap12 b c Q]; linarith)
      (by show -D a e Q < 0; rw [hD.swap12 e a Q]; linarith)
      (by show -D b Q S < 0; rw [hD.swap12 Q b S]; linarith)
      (by show -D Q a S < 0; rw [hD.swap12 a Q S]; linarith)
      (by show -D d c w < 0; rw [hD.swap12 c d w]; linarith)
      (by show -D e d w < 0; rw [hD.swap12 d e w]; linarith)
      (by show -D c b w < 0; rw [hD.swap12 b c w]; linarith)
    linarith
  · -- `B_3`
    rcases key r5 with hH | hR | ⟨x1, x2, x3⟩
    · exact Or.inl hH
    · exact Or.inr hR
    · exfalso
      have := hD.left_me_of_wedge i5 g5 i1 x1 x3
      linarith
  · -- `B_4`
    rcases key r2 with hH | hR | ⟨x1, x2, x3⟩
    · exact Or.inl hH
    · exact Or.inr hR
    · exfalso
      rw [hD.swap12 a m w] at r3
      linarith

/- ### Rotations, `H_1 ⊆ B_4`, and leaf A -/

lemma conv5D_rot {a b c d e : ℝ²} (h : Conv5D D a b c d e) : Conv5D D b c d e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h7, h8, ?_, h9, ?_, ?_, h10, ?_, ?_, ?_⟩ <;> rw [hD.cyc] <;> assumption

lemma inside5D_rot {a b c d e x : ℝ²} (h : Inside5D D a b c d e x) : Inside5D D b c d e a x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h2, h3, h4, h5, h1⟩

lemma inside5D_unrot {a b c d e x : ℝ²} (h : Inside5D D b c d e a x) : Inside5D D a b c d e x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h5, h1, h2, h3, h4⟩

/-- A point strictly inside `H_1 = S Q a e` that lies in one of `B_1, …, B_4` lies in `B_4`:
`H_1` is right of `m → b` (so not in `A_1`), not in the wedge `c m d` (so not in `A_2`) and
left of `m → e` (so not in `A_3`). -/
lemma H1_in_B4 {a b c d e m Q S p : ℝ²}
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (g2 : 0 < D b d m) (g5 : 0 < D e b m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (sB1 : D e a S < 0)
    (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (hne : D S a p ≠ 0) (hreg : InBsD D a b c d e m p) :
    D e m p < 0 ∧ D m a p < 0 ∧ D d e p < 0 ∧ D a b p < 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  obtain ⟨cSQa, cSQe, cSae, cQae⟩ := hD.H1_convex h3 qB1 sB1 qA2 hc1 hc2
  have hmba : D m b a < 0 := by rw [hD.cyc' b a m, hD.swap12 a b m]; linarith
  have hmbe : D m b e < 0 := by rw [hD.cyc' b e m, hD.swap12 e b m]; linarith
  have hmbp : D m b p < 0 :=
    hD.H1_lt cSQa cSae p1 p2 p3 p4 hne sA3.le qA3.le hmba hmbe.le
  have hmeS : 0 < D m e S := hD.left_me_of_wedge i5 g5 i1 sA1 sA3
  have hmeQ : 0 < D m e Q := hD.left_me_of_wedge i5 g5 i1 qA1 qA3
  have hmea : 0 < D m e a := by rw [hD.cyc' e a m]; exact i5
  have hmep : 0 < D m e p :=
    hD.H1_gt cSQa cSae p1 p2 p3 p4 hne hmeS.le hmeQ.le hmea (by rw [hD.self2])
  rcases hreg with ⟨⟨r1, r2, r3⟩, r4, r5⟩ | ⟨⟨r1, r2, r3⟩, r4, r5⟩ | ⟨⟨r1, r2, r3⟩, r4, r5⟩ |
      ⟨⟨r1, r2, r3⟩, r4, r5⟩
  · exfalso; rw [hD.swap12 m b p] at r1; linarith
  · exact (hD.not_wedge_cmd i2 g2 i3 hmbp r1 r3).elim
  · exfalso; linarith
  · exact ⟨r1, r3, r4, r5⟩

/-- Leaf A: `p` inside `H_1` (so in `B_4`), `w ∈ B_3`. The quadrilateral `S p e d` is convex
and `P`-empty, and `w` lies beyond its edge `d → S` inside the visibility region; the point of
that region nearest to the line `d S` closes a hole `S p e d U` (Harborth's
`{Q_{i-2}, S_i, Q_{i-1}, P_{i-1}, P_{i-2}}`). -/
lemma leafA {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m Q S p w : ℝ²} (hd : d ∈ P) (he : e ∈ P) (hS : S ∈ P) (hp : p ∈ P)
    (hw : w ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0)
    (w1 : D d m w < 0) (w2 : D d e w < 0) (w3 : D m e w < 0) (w4 : D c d w < 0)
    (w5 : D e a w < 0)
    (hall : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = p ∨ z = w) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  have hSde : D d e S < 0 := hD.Sde_of_H1 (b := b) (c := c) (m := m) (Q := Q) h6 sB1 p3 p4 p7
  obtain ⟨cSpd, hdSw, hSpw, hedw, cSed, cped, hSpQ⟩ :=
    hD.leafA_signs h1 h4 h6 i1 sA1 sA2 sB1 sB2 p1 p4 p6 p7 p8 hSde w2 w4 w5
  have cSpe : 0 < D S p e := by rw [hD.cyc e S p]; exact p4
  -- the candidate set beyond `d → S`
  set R := P.filter (fun u => D d S u < 0 ∧ 0 < D e d u ∧ 0 < D S p u) with hR
  have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hw, hdSw, hedw, hSpw⟩
  obtain ⟨U, hUR, hUmax⟩ := R.exists_max_image (fun u => D d S u) ⟨w, hwR⟩
  rw [Finset.mem_filter] at hUR
  obtain ⟨hUP, hU1, hU2, hU3⟩ := hUR
  refine ⟨S, p, e, d, U, hD.quad_extend hnz hS hp he hd hUP cSpe cSpd cSed cped ?_ hU1 hU2 hU3
    (fun u hu h1 h2 h3 => hUmax u (Finset.mem_filter.mpr ⟨hu, h1, h2, h3⟩))⟩
  -- emptiness of `S p e d`
  intro z hz ⟨j1, j2, j3, j4⟩
  rcases hall z hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;>
    rw [hz] at j1 j2 j3 j4
  · rw [hD.rev a d e] at j3; linarith
  · rw [hD.rev b d e] at j3; linarith
  · rw [hD.rev c d e] at j3; linarith
  · rw [hD.self2] at j3; exact lt_irrefl _ j3
  · rw [hD.self2] at j2; exact lt_irrefl _ j2
  · rw [hD.swap12 d e m] at j3; linarith
  · linarith
  · rw [hD.self3] at j1; exact lt_irrefl _ j1
  · rw [hD.self2] at j1; exact lt_irrefl _ j1
  · linarith

lemma leafBL_signs {a b c d e m Q S p w : ℝ²} (h1 : 0 < D a b c) (h3 : 0 < D a b e) (h5 : 0 < D a c e) (h6 : 0 < D a d e) (i1 : 0 < D a b m) (sA1 : D a m S < 0) (sA2 : D a b S < 0) (sB1 : D e a S < 0) (sB2 : D b c S < 0) (p3 : 0 < D a e p) (p4 : 0 < D e S p) (p5 : D e m p < 0) (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0) (w3 : D m a w < 0) (w4 : D d e w < 0) (w5 : D a b w < 0) (c1 : D e p w < 0) (c2 : D p a w < 0) (x1 : 0 < D S Q w) (x3 : 0 < D a e w) (x4 : 0 < D e S w) (hl : 0 < D p S w) :
    0 < D S w p ∧ 0 < D S w e ∧ 0 < D w p e ∧ 0 < D S w d ∧ D e S d < 0 ∧ 0 < D p e d ∧ D S w b < 0 ∧ D w p b < 0 ∧ D S w c < 0 ∧ D w p c < 0 ∧ D p e c < 0 ∧ D S w Q < 0 ∧ D p e m < 0 ∧ D p e a < 0 := by
  have k_Spw : D S p w < 0 := by have h := hl; rw [hD.swap12 S p w] at h; linarith
  have k_Sew : D S e w < 0 := by have h := x4; rw [hD.swap12 S e w] at h; linarith
  have k_epw : D e p w < 0 := c1
  have k_dew : D d e w < 0 := w4
  have k_aew : 0 < D a e w := x3
  have k_ade : 0 < D a d e := h6
  have k_adw : 0 < D a d w := by
    have g := hD.add a d e w
    rw [hD.swap12 a e w] at g
    linarith
  have k_abm : 0 < D a b m := i1
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_amw : 0 < D a m w := by have h := w3; rw [hD.swap12 a m w] at h; linarith
  have k_abw : D a b w < 0 := w5
  have k_Sam : D S a m < 0 := by have h := sA1; rw [hD.cyc S a m] at h; linarith
  have k_Saw : 0 < D S a w := by
    have g := hD.gp a b m S w
    rw [hD.swap12 S a w, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b w * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Sdw : D S d w < 0 := by
    have g := hD.gp w a d e S
    rw [hD.cyc' a d w, hD.rev S e w, hD.cyc' a e w, hD.rev S d w, hD.rev S a w, hD.cyc' d e w] at g
    have p0 : 0 < D a d w * -D S e w := mul_pos (by linarith) (by linarith)
    have p2 : 0 < -D S a w * D d e w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : 0 < D a e w * -D S d w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  have k_Sep : D S e p < 0 := by have h := p4; rw [hD.swap12 S e p] at h; linarith
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_dep : D d e p < 0 := p7
  have k_aep : 0 < D a e p := p3
  have k_Sde : D S d e < 0 := by
    have g := hD.gp e a d S p
    rw [hD.cyc' a d e, hD.swap12 S e p, hD.rev S a e, hD.swap12 d e p, hD.swap12 a e p, hD.rev S d e] at g
    have p0 : 0 < D a d e * -D S e p := mul_pos (by linarith) (by linarith)
    have p1 : -D S a e * -D d e p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : -D a e p * -D S d e < 0 := by linarith
    have r := pos_of_mul_neg_neg (by linarith) q
    linarith
  have k_abe : 0 < D a b e := h3
  have k_Sbe : 0 < D S b e := by
    have g := hD.add a b e S
    rw [hD.cyc S a b, hD.cyc S b e, hD.rev S a e] at g
    linarith
  have k_Sbw : 0 < D S b w := by
    have g := hD.gp S a b e w
    have p0 : 0 < D S a b * D S e w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < D S a w * D S b e := mul_pos (by linarith) (by linarith)
    have q : 0 < D S a e * D S b w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  have k_abp : D a b p < 0 := p8
  have k_apw : 0 < D a p w := by have h := c2; rw [hD.swap12 a p w] at h; linarith
  have k_bep : 0 < D b e p := by
    have g := hD.add a b e p
    rw [hD.swap12 a e p] at g
    linarith
  have k_bpw : 0 < D b p w := by
    have g := hD.gp p a b e w
    rw [hD.cyc' a b p, hD.swap12 e p w, hD.cyc' a e p, hD.swap12 b p w, hD.swap12 a p w, hD.cyc' b e p] at g
    have p0 : D a b p * -D e p w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : -D a p w * D b e p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : D a e p * -D b p w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Sbc : D S b c < 0 := by have h := sB2; rw [hD.cyc S b c] at h; linarith
  have k_abc : 0 < D a b c := h1
  have k_Sac : D S a c < 0 := by
    have g := hD.add a b c S
    rw [hD.cyc S a b, hD.cyc S b c, hD.rev S a c] at g
    linarith
  have k_ace : 0 < D a c e := h5
  have k_Sce : 0 < D S c e := by
    have g := hD.add a c e S
    rw [hD.cyc S a c, hD.cyc S c e, hD.rev S a e] at g
    linarith
  have k_Scw : 0 < D S c w := by
    have g := hD.gp S a c e w
    have p0 : 0 < D S a c * D S e w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < D S a w * D S c e := mul_pos (by linarith) (by linarith)
    have q : 0 < D S a e * D S c w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  have k_cep : 0 < D c e p := by
    have g := hD.gp e a c S p
    rw [hD.cyc' a c e, hD.swap12 S e p, hD.rev S a e, hD.swap12 c e p, hD.swap12 a e p, hD.rev S c e] at g
    have p0 : 0 < D a c e * -D S e p := mul_pos (by linarith) (by linarith)
    have p2 : 0 < -D a e p * -D S c e := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : 0 < -D S a e * -D c e p := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  have k_amp : 0 < D a m p := by have h := p6; rw [hD.swap12 a m p] at h; linarith
  have k_Sap : 0 < D S a p := by
    have g := hD.gp a b m S p
    rw [hD.swap12 S a p, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b p * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a p < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Scp : 0 < D S c p := by
    have g := hD.gp S a c e p
    have p0 : 0 < D S a c * D S e p := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : 0 < D S a p * D S c e := mul_pos (by linarith) (by linarith)
    have q : 0 < D S a e * D S c p := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  have k_cpw : 0 < D c p w := by
    have g := hD.gp p c e S w
    rw [hD.cyc' c e p, hD.swap12 S p w, hD.rev S c p, hD.swap12 e p w, hD.swap12 c p w, hD.rev S e p] at g
    have p0 : 0 < D c e p * -D S p w := mul_pos (by linarith) (by linarith)
    have p1 : -D S c p * -D e p w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : -D c p w * -D S e p < 0 := by linarith
    have r := neg_of_mul_neg_pos' (by linarith) q
    linarith
  have k_QSw : D Q S w < 0 := by have h := x1; rw [hD.swap12 Q S w] at h; linarith
  have k_emp : D e m p < 0 := p5
  exact ⟨(by rw [hD.swap23 S p w]; linarith), (by rw [hD.swap23 S e w]; linarith), (by rw [hD.rev e p w]; linarith), (by rw [hD.swap23 S d w]; linarith), (by rw [hD.cyc' S d e]; linarith), (by rw [hD.rev d e p]; linarith), (by rw [hD.swap23 S b w]; linarith), (by rw [hD.rev b p w]; linarith), (by rw [hD.swap23 S c w]; linarith), (by rw [hD.rev c p w]; linarith), (by rw [hD.rev c e p]; linarith), (by rw [hD.cyc Q S w]; linarith), (by rw [hD.cyc' e m p]; linarith), (by rw [hD.rev a e p]; linarith)⟩

/- ### Mirror transport for an abstract `D`, and the leaves `L1`, `B0`, `BR`, `BL` -/

lemma inAD_neg_iff_gen {a b m x : ℝ²} :
    InAD (fun p q r => -D p q r) b a m x ↔ InAD D a b m x := by
  simp only [InAD]
  rw [hD.swap12 m b x, hD.swap12 a b x, hD.swap12 a m x]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

lemma inside5D_neg_iff_gen {a b c d e x : ℝ²} :
    Inside5D (fun p q r => -D p q r) b a e d c x ↔ Inside5D D a b c d e x := by
  simp only [Inside5D]
  rw [hD.swap12 a b x, hD.swap12 e a x, hD.swap12 d e x, hD.swap12 c d x, hD.swap12 b c x]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma conv5D_neg_gen {a b c d e : ℝ²} (h : Conv5D D a b c d e) :
    Conv5D (fun p q r => -D p q r) b a e d c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [Conv5D]
  rw [hD.swap12 a b e, hD.swap12 a b d, hD.swap12 a b c, hD.swap23 b d e, hD.swap23 b c e,
    hD.swap23 b c d, hD.swap23 a d e, hD.swap23 a c e, hD.swap23 a c d, hD.rev c d e]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

lemma isHole5D_neg_gen {P : Set ℝ²} {v1 v2 v3 v4 v5 : ℝ²}
    (h : IsHole5D (fun p q r => -D p q r) P v1 v2 v3 v4 v5) : IsHole5D D P v5 v4 v3 v2 v1 := by
  obtain ⟨h1, h2, h3, h4, h5, hconv, hemp⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hconv
  have c1' : 0 < -D v1 v2 v3 := c1
  have c2' : 0 < -D v1 v2 v4 := c2
  have c3' : 0 < -D v1 v2 v5 := c3
  have c4' : 0 < -D v1 v3 v4 := c4
  have c5' : 0 < -D v1 v3 v5 := c5
  have c6' : 0 < -D v1 v4 v5 := c6
  have c7' : 0 < -D v2 v3 v4 := c7
  have c8' : 0 < -D v2 v3 v5 := c8
  have c9' : 0 < -D v2 v4 v5 := c9
  have c10' : 0 < -D v3 v4 v5 := c10
  refine ⟨h5, h4, h3, h2, h1, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hD.rev v3 v4 v5]; linarith
    · rw [hD.rev v2 v4 v5]; linarith
    · rw [hD.rev v1 v4 v5]; linarith
    · rw [hD.rev v2 v3 v5]; linarith
    · rw [hD.rev v1 v3 v5]; linarith
    · rw [hD.rev v1 v2 v5]; linarith
    · rw [hD.rev v2 v3 v4]; linarith
    · rw [hD.rev v1 v3 v4]; linarith
    · rw [hD.rev v1 v2 v4]; linarith
    · rw [hD.rev v1 v2 v3]; linarith
  · intro x hx ⟨j1, j2, j3, j4, j5⟩
    apply hemp x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show 0 < -D v1 v2 x; rw [hD.swap12 v1 v2 x] at j4; linarith
    · show 0 < -D v2 v3 x; rw [hD.swap12 v2 v3 x] at j3; linarith
    · show 0 < -D v3 v4 x; rw [hD.swap12 v3 v4 x] at j2; linarith
    · show 0 < -D v4 v5 x; rw [hD.swap12 v4 v5 x] at j1; linarith
    · show 0 < -D v5 v1 x; rw [hD.swap12 v5 v1 x] at j5; linarith

/-- Leaf `L1`: no further point inside `H_1 = S Q a e` and some further point in `R_1`:
`quad_extend` on `H_1`. -/
lemma leafH1 {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m Q S w1 w2 : ℝ²} (ha : a ∈ P) (he : e ∈ P) (hQ : Q ∈ P) (hS : S ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (sB1 : D e a S < 0)
    (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hall : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = w1 ∨ z = w2)
    (hn1 : ¬ (0 < D S Q w1 ∧ 0 < D Q a w1 ∧ 0 < D a e w1 ∧ 0 < D e S w1))
    (hn2 : ¬ (0 < D S Q w2 ∧ 0 < D Q a w2 ∧ 0 < D a e w2 ∧ 0 < D e S w2))
    (hR : ∃ w ∈ P, D e S w < 0 ∧ 0 < D a e w ∧ 0 < D S Q w) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨cSQa, cSQe, cSae, cQae⟩ := hD.H1_convex h3 qB1 sB1 qA2 hc1 hc2
  obtain ⟨nb, nc, nd, nm⟩ := hD.H1_not_bcdm (p := Q) h5 h6 i5 hc2
  obtain ⟨w0, hw0, hw0'⟩ := hR
  set R := P.filter (fun u => D e S u < 0 ∧ 0 < D a e u ∧ 0 < D S Q u) with hRdef
  obtain ⟨U, hUR, hUmax⟩ := R.exists_max_image (fun u => D e S u)
    ⟨w0, Finset.mem_filter.mpr ⟨hw0, hw0'⟩⟩
  rw [Finset.mem_filter] at hUR
  obtain ⟨hUP, hU1, hU2, hU3⟩ := hUR
  refine ⟨S, Q, a, e, U, hD.quad_extend hnz hS hQ ha he hUP cSQa cSQe cSae cQae ?_ hU1 hU2 hU3
    (fun u hu k1 k2 k3 => hUmax u (Finset.mem_filter.mpr ⟨hu, k1, k2, k3⟩))⟩
  intro z hz ⟨j1, j2, j3, j4⟩
  rcases hall z hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;>
    rw [hz] at j1 j2 j3 j4
  · rw [hD.self2] at j2; exact lt_irrefl _ j2
  · linarith
  · linarith
  · linarith
  · rw [hD.self2] at j3; exact lt_irrefl _ j3
  · linarith
  · rw [hD.self2] at j1; exact lt_irrefl _ j1
  · rw [hD.self3] at j1; exact lt_irrefl _ j1
  · exact hn1 ⟨j1, j2, j3, j4⟩
  · exact hn2 ⟨j1, j2, j3, j4⟩

/-- Leaf `B0`: two points `x y` of `A_4`, `x` nearest to the line `e a`, `y` outside the cone at
`x` (left of `e → x` or left of `x → a`), and no other point of `P` in `A_4`: W4's `hole_case1`
rotated to the edge `e a` (or its mirror). -/
lemma leafB0 {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m x y : ℝ²} (ha : a ∈ P) (he : e ∈ P) (hm : m ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (huniq : ∀ z ∈ P, Inside5D D a b c d e z → z = m)
    (hxA : InAD D e a m x) (hyA : InAD D e a m y)
    (hxmax : ∀ z ∈ P, InAD D e a m z → D e a z ≤ D e a x)
    (hA4 : ∀ z ∈ P, InAD D e a m z → z = x ∨ z = y)
    (hout : 0 < D e x y ∨ 0 < D x a y) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  have h' : Conv5D D e a b c d := hD.conv5D_rot (hD.conv5D_rot (hD.conv5D_rot (hD.conv5D_rot h)))
  have hin' : Inside5D D e a b c d m :=
    hD.inside5D_rot (hD.inside5D_rot (hD.inside5D_rot (hD.inside5D_rot hin)))
  have huniq' : ∀ z ∈ P, Inside5D D e a b c d z → z = m :=
    fun z hz hz' => huniq z hz (hD.inside5D_rot hz')
  rcases hout with hout | hout
  · refine ⟨e, x, y, a, m, hD.hole_case1 hnz he ha hm h' hin' huniq' hx hxA hxmax hy hyA hout ?_⟩
    intro z hz hzA hz1
    rcases hA4 z hz hzA with hzx | hzy
    · rw [hzx, hD.self2] at hz1; exact absurd hz1 (lt_irrefl _)
    · rw [hzy]
  · -- mirror
    have hD' := hD.neg
    have hnz' : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
        (fun p q r => -D p q r) x y z ≠ 0 :=
      fun x hx y hy z hz k1 k2 k3 => neg_ne_zero.mpr (hnz x hx y hy z hz k1 k2 k3)
    have h'' : Conv5D (fun p q r => -D p q r) a e d c b := hD.conv5D_neg_gen h'
    have hin'' : Inside5D (fun p q r => -D p q r) a e d c b m := hD.inside5D_neg_iff_gen.mpr hin'
    have huniq'' : ∀ z ∈ P, Inside5D (fun p q r => -D p q r) a e d c b z → z = m :=
      fun z hz hz' => huniq' z hz (hD.inside5D_neg_iff_gen.mp hz')
    have hxmax' : ∀ z ∈ P, InAD (fun p q r => -D p q r) a e m z →
        (fun p q r => -D p q r) a e z ≤ (fun p q r => -D p q r) a e x := by
      intro z hz hzA
      have := hxmax z hz (hD.inAD_neg_iff_gen.mp hzA)
      show -D a e z ≤ -D a e x
      rw [hD.swap12 e a z, hD.swap12 e a x]
      linarith
    have hout' : 0 < (fun p q r => -D p q r) a x y := by
      show 0 < -D a x y; rw [hD.swap12 x a y]; linarith
    refine ⟨m, e, y, x, a, hD.isHole5D_neg_gen (hD'.hole_case1 hnz' ha he hm h'' hin'' huniq'' hx
      (hD.inAD_neg_iff_gen.mpr hxA) hxmax' hy (hD.inAD_neg_iff_gen.mpr hyA) hout' ?_)⟩
    intro z hz hzA hz1
    rcases hA4 z hz (hD.inAD_neg_iff_gen.mp hzA) with hzx | hzy
    · exfalso; rw [hzx] at hz1; have : (0:ℝ) < -D a x x := hz1; rw [hD.self2] at this; linarith
    · rw [hzy]

/-- Leaf `BR`: `p` inside `H_1` (in `B_4`), `w ∈ B_4` inside `H_1` or in `R_1`, in the cone at
`p` and right of `p → S`: `quad_extend` on `S Q a p` with `w` beyond `p → S` (Harborth's
`{S_{i-1}, S_i, Q_i, P_i, Q_{i-1}}`). -/
lemma leafBR {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m Q S p w : ℝ²} (ha : a ∈ P) (hQ : Q ∈ P) (hS : S ∈ P) (hp : p ∈ P)
    (hw : w ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0)
    (c2 : D p a w < 0) (x1 : 0 < D S Q w) (hr : D p S w < 0)
    (hall : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = p ∨ z = w) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  obtain ⟨cSQa, cSQe, cSae, cQae⟩ := hD.H1_convex h3 qB1 sB1 qA2 hc1 hc2
  obtain ⟨cSap, hapw, hapd, hQac⟩ := hD.leafBR_signs h1 h6 i1 qA2 qB2 sA1 sA2 p3 p6 p7 p8 c2
  obtain ⟨nb, -, -, -⟩ := hD.H1_not_bcdm (p := Q) h5 h6 i5 hc2
  set R := P.filter (fun u => D p S u < 0 ∧ 0 < D a p u ∧ 0 < D S Q u) with hRdef
  obtain ⟨U, hUR, hUmax⟩ := R.exists_max_image (fun u => D p S u)
    ⟨w, Finset.mem_filter.mpr ⟨hw, hr, hapw, x1⟩⟩
  rw [Finset.mem_filter] at hUR
  obtain ⟨hUP, hU1, hU2, hU3⟩ := hUR
  refine ⟨S, Q, a, p, U, hD.quad_extend hnz hS hQ ha hp hUP cSQa p1 cSap p2 ?_ hU1 hU2 hU3
    (fun u hu k1 k2 k3 => hUmax u (Finset.mem_filter.mpr ⟨hu, k1, k2, k3⟩))⟩
  intro z hz ⟨j1, j2, j3, j4⟩
  rcases hall z hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;>
    rw [hz] at j1 j2 j3 j4
  · rw [hD.self2] at j2; exact lt_irrefl _ j2
  · linarith
  · linarith
  · linarith
  · rw [hD.cyc e a p, hD.swap12 a e p] at j3; linarith
  · rw [hD.cyc m a p] at j3; linarith
  · rw [hD.self2] at j1; exact lt_irrefl _ j1
  · rw [hD.self3] at j1; exact lt_irrefl _ j1
  · rw [hD.self2] at j3; exact lt_irrefl _ j3
  · linarith

/-- Leaf `BL`: `p` and `w` both inside `H_1` (in `B_4`), `w` in the cone at `p` and left of
`p → S`: `quad_extend` on `S w p e` with `d` beyond `e → S` (Harborth's
`{S_i, S_{i-1}, Q_{i-1}, P_{i-1}, P_{i-2}}`). -/
lemma leafBL {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m Q S p w : ℝ²} (hd : d ∈ P) (he : e ∈ P) (hS : S ∈ P) (hp : p ∈ P)
    (hw : w ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (hSA : InAD D a b m S) (sB1 : D e a S < 0) (sB2 : D b c S < 0)
    (p3 : 0 < D a e p) (p4 : 0 < D e S p) (p5 : D e m p < 0) (p6 : D m a p < 0)
    (p7 : D d e p < 0) (p8 : D a b p < 0)
    (w3 : D m a w < 0) (w4 : D d e w < 0) (w5 : D a b w < 0)
    (c1 : D e p w < 0) (c2 : D p a w < 0)
    (x1 : 0 < D S Q w) (x3 : 0 < D a e w) (x4 : 0 < D e S w) (hl : 0 < D p S w)
    (hall : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = p ∨ z = w) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  obtain ⟨cSwp, cSwe, cwpe, hSwd, heSd, hped, nb, -, nc, -, -, nQ, nm, na⟩ :=
    hD.leafBL_signs h1 h3 h5 h6 i1 sA1 sA2 sB1 sB2 p3 p4 p5 p6 p7 p8 w3 w4 w5 c1 c2 x1 x3 x4 hl
  have cSpe : 0 < D S p e := by rw [hD.cyc e S p]; exact p4
  set R := P.filter (fun u => D e S u < 0 ∧ 0 < D p e u ∧ 0 < D S w u) with hRdef
  obtain ⟨U, hUR, hUmax⟩ := R.exists_max_image (fun u => D e S u)
    ⟨d, Finset.mem_filter.mpr ⟨hd, heSd, hped, hSwd⟩⟩
  rw [Finset.mem_filter] at hUR
  obtain ⟨hUP, hU1, hU2, hU3⟩ := hUR
  refine ⟨S, w, p, e, U, hD.quad_extend hnz hS hw hp he hUP cSwp cSwe cSpe cwpe ?_ hU1 hU2 hU3
    (fun u hu k1 k2 k3 => hUmax u (Finset.mem_filter.mpr ⟨hu, k1, k2, k3⟩))⟩
  intro z hz ⟨j1, j2, j3, j4⟩
  rcases hall z hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;>
    rw [hz] at j1 j2 j3 j4
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [hD.self2] at j3; exact lt_irrefl _ j3
  · linarith
  · linarith
  · rw [hD.self3] at j1; exact lt_irrefl _ j1
  · rw [hD.self2] at j2; exact lt_irrefl _ j2
  · rw [hD.self2] at j1; exact lt_irrefl _ j1

/- ### The hard leaf: a further point inside `H_1` -/

lemma inBsD_neg_iff {a b c d e m w : ℝ²} :
    InBsD (fun p q r => -D p q r) b a e d c m w ↔ InBsD D a b c d e m w := by
  simp only [InBsD]
  rw [hD.inAD_neg_iff_gen, hD.inAD_neg_iff_gen, hD.inAD_neg_iff_gen, hD.inAD_neg_iff_gen]
  rw [hD.swap12 a b w, hD.swap12 d e w, hD.swap12 e a w, hD.swap12 c d w, hD.swap12 b c w]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩))
    · exact Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩)
    · exact Or.inl ⟨h1, by linarith, by linarith⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩))
    · exact Or.inr (Or.inl ⟨h1, by linarith, by linarith⟩)
    · exact Or.inl ⟨h1, by linarith, by linarith⟩

lemma F1_sign {a b c d e m Q S p w : ℝ²} (i1 : 0 < D a b m) (sA1 : D a m S < 0) (sA2 : D a b S < 0) (sB1 : D e a S < 0) (p4 : 0 < D e S p) (p6 : D m a p < 0) (p8 : D a b p < 0) (w3 : D m a w < 0) (w5 : D a b w < 0) (x1 : D e S w < 0) :
    D p S w < 0 := by
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_abm : 0 < D a b m := i1
  have k_Sab : D S a b < 0 := by have h := sA2; rw [hD.cyc S a b] at h; linarith
  have k_amp : 0 < D a m p := by have h := p6; rw [hD.swap12 a m p] at h; linarith
  have k_abp : D a b p < 0 := p8
  have k_Sam : D S a m < 0 := by have h := sA1; rw [hD.cyc S a m] at h; linarith
  have k_Sap : 0 < D S a p := by
    have g := hD.gp a b m S p
    rw [hD.swap12 S a p, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b p * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a p < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Sew : 0 < D S e w := by have h := x1; rw [hD.swap12 S e w] at h; linarith
  have k_amw : 0 < D a m w := by have h := w3; rw [hD.swap12 a m w] at h; linarith
  have k_abw : D a b w < 0 := w5
  have k_Saw : 0 < D S a w := by
    have g := hD.gp a b m S w
    rw [hD.swap12 S a w, hD.cyc S a b, hD.cyc S a m] at g
    have p1 : D S a b * D a m w < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have p2 : 0 < D a b w * D S a m := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have q : D a b m * -D S a w < 0 := by linarith
    have r := neg_of_mul_neg_pos (by linarith) q
    linarith
  have k_Sep : D S e p < 0 := by have h := p4; rw [hD.swap12 S e p] at h; linarith
  have k_Spw : 0 < D S p w := by
    have g := hD.gp S a e p w
    have p1 : 0 < D S a p * D S e w := mul_pos (by linarith) (by linarith)
    have p2 : D S a w * D S e p < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have q : 0 < D S a e * D S p w := by linarith
    have r := pos_of_mul_pos_pos (by linarith) q
    linarith
  exact (by rw [hD.swap12 S p w]; linarith)

lemma F2_sign {a b c d e m Q S p w : ℝ²} (sB1 : D e a S < 0) (p3 : 0 < D a e p) (p4 : 0 < D e S p) (x1 : D e S w < 0) (x2 : 0 < D a e w) :
    0 < D e w p := by
  have k_Sae : 0 < D S a e := by have h := sB1; rw [hD.rev S a e] at h; linarith
  have k_aep : 0 < D a e p := p3
  have k_Sew : 0 < D S e w := by have h := x1; rw [hD.swap12 S e w] at h; linarith
  have k_aew : 0 < D a e w := x2
  have k_Sep : D S e p < 0 := by have h := p4; rw [hD.swap12 S e p] at h; linarith
  have k_epw : D e p w < 0 := by
    have g := hD.gp e a S p w
    rw [hD.rev S a e, hD.swap12 a e p, hD.swap12 S e w, hD.swap12 a e w, hD.swap12 S e p] at g
    have p1 : 0 < -D a e p * -D S e w := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have p2 : -D a e w * -D S e p < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have q : 0 < -D S a e * D e p w := by linarith
    have r := neg_of_mul_pos_neg (by linarith) q
    linarith
  exact (by rw [hD.swap23 e p w]; linarith)

/-- Sub-case (i) is impossible: `w ∈ B_4 ∩ R_1` in the cone at `p` is right of `p → S`.
(Numerically: the hill-climb `twoA_tools/twoA_hill.py` drives every other condition strictly
positive while `D p S w` tends to `0` from below.) -/
lemma subcase_i_false {a b c d e m Q S p w : ℝ²}
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (g1 : 0 < D a c m) (g2 : 0 < D b d m) (g3 : 0 < D c e m) (g4 : 0 < D d a m) (g5 : 0 < D e b m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hsQ : D a b S ≤ D a b Q)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (p5 : D e m p < 0) (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0)
    (w1 : D e m w < 0) (w2 : D e a w < 0) (w3 : D m a w < 0) (w4 : D d e w < 0)
    (w5 : D a b w < 0) (x1 : D e S w < 0) (x2 : 0 < D a e w) (x3 : 0 < D S Q w)
    (c1 : D e p w < 0) (c2 : D p a w < 0) (hl : 0 < D p S w) : False := by
  obtain ⟨i1, -, -, -, -⟩ := hin
  obtain ⟨sA1, sA2, -⟩ := hSA
  have := hD.F1_sign (b := b) (c := c) (d := d) (Q := Q) i1 sA1 sA2 sB1 p4 p6 p8 w3 w5 x1
  linarith

/-- Sub-case (ii) is impossible: if `w ∈ B_4 ∩ R_1` is at least as near to `e a` as `p`, then
`p` is not in the cone at `w`. (Numerically: `D e w p` tends to `0` from below.) -/
lemma subcase_ii_false {a b c d e m Q S p w : ℝ²}
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (g1 : 0 < D a c m) (g2 : 0 < D b d m) (g3 : 0 < D c e m) (g4 : 0 < D d a m) (g5 : 0 < D e b m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hsQ : D a b S ≤ D a b Q)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (p5 : D e m p < 0) (p6 : D m a p < 0) (p7 : D d e p < 0) (p8 : D a b p < 0)
    (w1 : D e m w < 0) (w2 : D e a w < 0) (w3 : D m a w < 0) (w4 : D d e w < 0)
    (w5 : D a b w < 0) (x1 : D e S w < 0) (x2 : 0 < D a e w) (x3 : 0 < D S Q w)
    (hnear : D e a p ≤ D e a w) (c1 : D e w p < 0) (c2 : D w a p < 0) : False := by
  have := hD.F2_sign (b := b) (c := c) (d := d) (m := m) (Q := Q) sB1 p3 p4 x1 x2
  linarith

/-- The hard leaf: `p` strictly inside `H_1 = S Q a e`, `w` the other further point, `w` neither
inside `H_2` nor in `R_2`. -/
lemma hard_leaf {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m Q S p w : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P)
    (hm : m ∈ P) (hQ : Q ∈ P) (hS : S ∈ P) (hp : p ∈ P) (hw : w ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (huniq : ∀ z ∈ P, Inside5D D a b c d e z → z = m)
    (g1 : 0 < D a c m) (g2 : 0 < D b d m) (g3 : 0 < D c e m) (g4 : 0 < D d a m) (g5 : 0 < D e b m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hsQ : D a b S ≤ D a b Q)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (hregp : InBsD D a b c d e m p) (hregw : InBsD D a b c d e m w)
    (hwH2 : ¬ (0 < D Q S w ∧ 0 < D S c w ∧ 0 < D c b w ∧ 0 < D b Q w))
    (hwR2 : ¬ (D S c w < 0 ∧ 0 < D Q S w ∧ 0 < D c b w))
    (hp8 : p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d ∧ p ≠ e ∧ p ≠ m ∧ p ≠ Q ∧ p ≠ S)
    (hw8 : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e ∧ w ≠ m ∧ w ≠ Q ∧ w ≠ S) (hpw : p ≠ w)
    (hall : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = p ∨ z = w) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  classical
  have hC := h; have hI := hin; have hQA' := hQA; have hSA' := hSA
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  obtain ⟨hpa, hpb, hpc, hpd, hpe, hpm, hpQ, hpS⟩ := hp8
  obtain ⟨hwa, hwb, hwc, hwd, hwe, hwm, hwQ, hwS⟩ := hw8
  have hQS : Q ≠ S := by rintro rfl; rw [hD.self2] at hc1; exact lt_irrefl _ hc1
  have hSa : S ≠ a := by rintro rfl; rw [hD.self2] at sB1; exact lt_irrefl _ sB1
  have hSc : S ≠ c := by rintro rfl; rw [hD.self2] at sB2; exact lt_irrefl _ sB2
  have hQb : Q ≠ b := by rintro rfl; rw [hD.self2] at qA2; exact lt_irrefl _ qA2
  have hall' : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = w ∨ z = p := fun z hz => by
    rcases hall z hz with k | k | k | k | k | k | k | k | k | k <;> simp [k]
  -- `p ∈ B_4`, `S` beyond `d e`
  have hSap : D S a p ≠ 0 := hnz S hS a ha p hp hSa hpa.symm hpS.symm
  obtain ⟨p5, p6, p7, p8⟩ :=
    hD.H1_in_B4 hC hI g2 g5 hQA' hSA' qB1 sB1 hc1 hc2 p1 p2 p3 p4 hSap hregp
  have p3' : D e a p < 0 := by rw [hD.swap12 a e p]; linarith
  have hSde : D d e S < 0 := hD.Sde_of_H1 (b := b) (c := c) (m := m) (Q := Q) h6 sB1 p3 p4 p7
  -- `w` is right of `Q → S`
  have hQSw : D Q S w ≠ 0 := hnz Q hQ S hS w hw hQS hwS.symm hwQ.symm
  rcases lt_or_gt_of_ne hQSw with hlt | hgt
  swap
  · -- left of `Q → S`: `w` would be inside `H_2` or in `R_2`
    exfalso
    have hne1' : (fun p q r => -D p q r) c S w ≠ 0 :=
      neg_ne_zero.mpr (hnz c hc S hS w hw hSc.symm hwS.symm hwc.symm)
    have hne2' : (fun p q r => -D p q r) Q b w ≠ 0 :=
      neg_ne_zero.mpr (hnz Q hQ b hb w hw hQb hwb.symm hwQ.symm)
    have hm := hD.neg.cover_right (a := b) (b := a) (c := e) (d := d) (e := c) (m := m) (Q := Q)
      (S := S) (w := w) (hD.conv5D_neg_gen hC) (hD.inside5D_neg_iff_gen.mpr hI)
      (by show 0 < -D b e m; rw [hD.swap12 e b m]; linarith)
      (by show 0 < -D a d m; rw [hD.swap12 d a m]; linarith)
      (by show 0 < -D e c m; rw [hD.swap12 c e m]; linarith)
      (by show 0 < -D d b m; rw [hD.swap12 b d m]; linarith)
      (by show 0 < -D c a m; rw [hD.swap12 a c m]; linarith)
      (hD.inAD_neg_iff_gen.mpr hQA') (hD.inAD_neg_iff_gen.mpr hSA')
      (by show -D c b Q < 0; rw [hD.swap12 b c Q]; linarith)
      (by show -D a e Q < 0; rw [hD.swap12 e a Q]; linarith)
      (by show -D c b S < 0; rw [hD.swap12 b c S]; linarith)
      (by show -D a e S < 0; rw [hD.swap12 e a S]; linarith)
      (by show -D b Q S < 0; rw [hD.swap12 Q b S]; linarith)
      (by show -D Q a S < 0; rw [hD.swap12 a Q S]; linarith)
      (hD.inBsD_neg_iff.mpr hregw) (by show -D Q S w < 0; linarith) hne1' hne2'
    rcases hm with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3⟩
    · have k1' : 0 < -D S Q w := k1
      have k2' : 0 < -D Q b w := k2
      have k3' : 0 < -D b c w := k3
      have k4' : 0 < -D c S w := k4
      rw [hD.swap12 Q S w] at k1'; rw [hD.swap12 b Q w] at k2'; rw [hD.swap12 c b w] at k3'
      rw [hD.swap12 S c w] at k4'
      exact hwH2 ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have k1' : -D c S w < 0 := k1
      have k2' : 0 < -D b c w := k2
      have k3' : 0 < -D S Q w := k3
      rw [hD.swap12 S c w] at k1'; rw [hD.swap12 c b w] at k2'; rw [hD.swap12 Q S w] at k3'
      exact hwR2 ⟨by linarith, by linarith, by linarith⟩
  -- right of `Q → S`: `w` inside `H_1` or in `R_1`
  have hne1 : D e S w ≠ 0 := hnz e he S hS w hw (by rintro rfl; rw [hD.self3] at sB1; exact lt_irrefl _ sB1)
    hwS.symm hwe.symm
  have hne2 : D Q a w ≠ 0 := hnz Q hQ a ha w hw
    (by rintro rfl; rw [hD.self2] at qB1; exact lt_irrefl _ qB1) hwa.symm hwQ.symm
  have hwsides := hD.cover_right hC hI g1 g2 g3 g4 g5 hQA' hSA' qB1 qB2 sB1 sB2 hc1 hc2 hregw hlt
    hne1 hne2
  have hwx1 : 0 < D S Q w := by
    rcases hwsides with ⟨k, -, -, -⟩ | ⟨-, -, k⟩ <;> exact k
  rcases hregw with ⟨⟨r1, r2, r3⟩, r4, r5⟩ | ⟨⟨r1, r2, r3⟩, r4, r5⟩ | ⟨⟨r1, r2, r3⟩, r4, r5⟩ |
      ⟨⟨r1, r2, r3⟩, r4, r5⟩
  · -- `B_1`: impossible, `S` would not be beyond `d e`
    exfalso
    obtain ⟨-, -, hdeS⟩ := hD.B1_right_QS_facts h1 h2 h3 h4 h6 h7 h9 i1 qA2 qA3 qB1 sA2 sA3
      sB1 hc1 hc2 r1 r2 r4 r5 hlt
    linarith
  · -- `B_2`: left of `Q → S`
    exfalso
    have := hD.neg.B3_right_QS (a := b) (b := a) (c := e) (d := d) (e := c) (m := m) (Q := Q)
      (S := S) (w := w)
      (by show 0 < -D b a e; rw [hD.swap12 a b e]; linarith)
      (by show 0 < -D b e d; rw [hD.swap23 b d e]; linarith)
      (by show 0 < -D b e c; rw [hD.swap23 b c e]; linarith)
      (by show 0 < -D b d c; rw [hD.swap23 b c d]; linarith)
      (by show -D b a Q < 0; rw [hD.swap12 a b Q]; linarith)
      (by show -D c b Q < 0; rw [hD.swap12 b c Q]; linarith)
      (by show -D a e Q < 0; rw [hD.swap12 e a Q]; linarith)
      (by show -D b Q S < 0; rw [hD.swap12 Q b S]; linarith)
      (by show -D Q a S < 0; rw [hD.swap12 a Q S]; linarith)
      (by show -D d c w < 0; rw [hD.swap12 c d w]; linarith)
      (by show -D e d w < 0; rw [hD.swap12 d e w]; linarith)
      (by show -D c b w < 0; rw [hD.swap12 b c w]; linarith)
    linarith
  · -- `B_3`: leaf A
    exact hD.leafA hnz hd he hS hp hw hC hI hQA' hSA' qB1 qB2 sB1 sB2 hc1 hc2 p1 p2 p3 p4 p6 p7
      p8 r1 r2 r3 r4 r5 hall
  · -- `B_4`
    have hA4 : ∀ z ∈ P, InAD D e a m z → z = p ∨ z = w := by
      intro z hz ⟨k1, k2, k3⟩
      rcases hall z hz with k | k | k | k | k | k | k | k | k | k <;> rw [k] at k1 k2 k3
      · rw [hD.self2] at k2; exact absurd k2 (lt_irrefl _)
      · rw [hD.cyc' a b e] at k2; linarith
      · rw [hD.cyc' a c e] at k2; linarith
      · rw [hD.cyc' a d e] at k2; linarith
      · rw [hD.self3] at k2; exact absurd k2 (lt_irrefl _)
      · linarith
      · rw [hD.swap12 a m Q] at k3; linarith
      · rw [hD.swap12 a m S] at k3; linarith
      · exact Or.inl k
      · exact Or.inr k
    have hepw : D e p w ≠ 0 := hnz e he p hp w hw hpe.symm hpw hwe.symm
    have hpaw : D p a w ≠ 0 := hnz p hp a ha w hw hpa hwa.symm hpw
    have hewp : D e w p ≠ 0 := hnz e he w hw p hp hwe.symm hpw.symm hpe.symm
    have hwap : D w a p ≠ 0 := hnz w hw a ha p hp hwa hpa.symm hpw.symm
    have hpSw : D p S w ≠ 0 := hnz p hp S hS w hw hpS hwS.symm hpw
    have hwSp : D w S p ≠ 0 := hnz w hw S hS p hp hwS hpS.symm hpw.symm
    rcases le_total (D e a w) (D e a p) with hwle | hple
    · -- apex `p`
      have hxmax : ∀ z ∈ P, InAD D e a m z → D e a z ≤ D e a p := by
        intro z hz hzA
        rcases hA4 z hz hzA with k | k <;> rw [k]
        · exact hwle
      by_cases hout : 0 < D e p w ∨ 0 < D p a w
      · exact hD.leafB0 hnz ha he hm hp hw hC hI huniq ⟨p5, p3', p6⟩ ⟨r1, r2, r3⟩ hxmax hA4 hout
      push_neg at hout
      have c1 : D e p w < 0 := lt_of_le_of_ne hout.1 hepw
      have c2 : D p a w < 0 := lt_of_le_of_ne hout.2 hpaw
      rcases lt_or_gt_of_ne hpSw with hr | hl
      · exact hD.leafBR hnz ha hQ hS hp hw hC hI hQA' hSA' qB1 qB2 sB1 hc1 hc2 p1 p2 p3 p4 p6 p7
          p8 c2 hwx1 hr hall
      rcases hwsides with ⟨x1, x2, x3, x4⟩ | ⟨x1, x2, x3⟩
      · exact hD.leafBL hnz hd he hS hp hw hC hI hSA' sB1 sB2 p3 p4 p5 p6 p7 p8 r3 r4 r5 c1 c2
          x1 x3 x4 hl hall
      · exact (hD.subcase_i_false hC hI g1 g2 g3 g4 g5 hQA' hSA' qB1 qB2 sB1 sB2 hc1 hc2 hsQ p1 p2
          p3 p4 p5 p6 p7 p8 r1 r2 r3 r4 r5 x1 x2 x3 c1 c2 hl).elim
    · -- apex `w`
      have hxmax : ∀ z ∈ P, InAD D e a m z → D e a z ≤ D e a w := by
        intro z hz hzA
        rcases hA4 z hz hzA with k | k <;> rw [k]
        exact hple
      by_cases hout : 0 < D e w p ∨ 0 < D w a p
      · exact hD.leafB0 hnz ha he hm hw hp hC hI huniq ⟨r1, r2, r3⟩ ⟨p5, p3', p6⟩ hxmax
          (fun z hz hzA => (hA4 z hz hzA).symm) hout
      push_neg at hout
      have c1 : D e w p < 0 := lt_of_le_of_ne hout.1 hewp
      have c2 : D w a p < 0 := lt_of_le_of_ne hout.2 hwap
      rcases hwsides with ⟨x1, x2, x3, x4⟩ | ⟨x1, x2, x3⟩
      · rcases lt_or_gt_of_ne hwSp with hr | hl
        · exact hD.leafBR hnz ha hQ hS hw hp hC hI hQA' hSA' qB1 qB2 sB1 hc1 hc2 x1 x2 x3 x4 r3
            r4 r5 c2 p1 hr hall'
        · exact hD.leafBL hnz hd he hS hw hp hC hI hSA' sB1 sB2 x3 x4 r1 r3 r4 r5 p6 p7 p8 c1 c2
            p1 p3 p4 hl hall'
      · exact (hD.subcase_ii_false hC hI g1 g2 g3 g4 g5 hQA' hSA' qB1 qB2 sB1 sB2 hc1 hc2 hsQ p1
          p2 p3 p4 p5 p6 p7 p8 r1 r2 r3 r4 r5 x1 x2 x3 hple c1 c2).elim

/-- Dispatch for a further point `p` strictly inside `H_1`: the other point `w` is not inside
`H_2` (else `S` would be beyond `d e` and `c d`), if it is in `R_2` the mirror of `leafH1`
applies, otherwise `hard_leaf`. -/
lemma dispatch_H1 {P : Finset ℝ²}
    (hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → D x y z ≠ 0)
    {a b c d e m Q S p w : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P)
    (hm : m ∈ P) (hQ : Q ∈ P) (hS : S ∈ P) (hp : p ∈ P) (hw : w ∈ P)
    (h : Conv5D D a b c d e) (hin : Inside5D D a b c d e m)
    (huniq : ∀ z ∈ P, Inside5D D a b c d e z → z = m)
    (g1 : 0 < D a c m) (g2 : 0 < D b d m) (g3 : 0 < D c e m) (g4 : 0 < D d a m) (g5 : 0 < D e b m)
    (hQA : InAD D a b m Q) (hSA : InAD D a b m S) (qB1 : D e a Q < 0) (qB2 : D b c Q < 0)
    (sB1 : D e a S < 0) (sB2 : D b c S < 0) (hc1 : D a Q S < 0) (hc2 : D Q b S < 0)
    (hsQ : D a b S ≤ D a b Q)
    (p1 : 0 < D S Q p) (p2 : 0 < D Q a p) (p3 : 0 < D a e p) (p4 : 0 < D e S p)
    (hregp : InBsD D a b c d e m p) (hregw : InBsD D a b c d e m w)
    (hp8 : p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d ∧ p ≠ e ∧ p ≠ m ∧ p ≠ Q ∧ p ≠ S)
    (hw8 : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e ∧ w ≠ m ∧ w ≠ Q ∧ w ≠ S) (hpw : p ≠ w)
    (hall : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = p ∨ z = w) :
    ∃ v1 v2 v3 v4 v5, IsHole5D D (P : Set ℝ²) v1 v2 v3 v4 v5 := by
  classical
  have hC := h; have hI := hin; have hQA' := hQA; have hSA' := hSA
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨qA1, qA2, qA3⟩ := hQA
  obtain ⟨sA1, sA2, sA3⟩ := hSA
  obtain ⟨hpa, hpb, hpc, hpd, hpe, hpm, hpQ, hpS⟩ := hp8
  obtain ⟨hwa, hwb, hwc, hwd, hwe, hwm, hwQ, hwS⟩ := hw8
  have hSa : S ≠ a := by rintro rfl; rw [hD.self2] at sB1; exact lt_irrefl _ sB1
  have hSb : S ≠ b := by rintro rfl; rw [hD.self3] at sB2; exact lt_irrefl _ sB2
  -- mirror data
  have hD' := hD.neg
  have hC' : Conv5D (fun p q r => -D p q r) b a e d c := hD.conv5D_neg_gen hC
  have hI' : Inside5D (fun p q r => -D p q r) b a e d c m := hD.inside5D_neg_iff_gen.mpr hI
  have hQA'' := hD.inAD_neg_iff_gen.mpr hQA'
  have hSA'' := hD.inAD_neg_iff_gen.mpr hSA'
  have qB1' : (fun p q r => -D p q r) c b Q < 0 := by show -D c b Q < 0; rw [hD.swap12 b c Q]; linarith
  have sB1' : (fun p q r => -D p q r) c b S < 0 := by show -D c b S < 0; rw [hD.swap12 b c S]; linarith
  have hc1' : (fun p q r => -D p q r) b Q S < 0 := by show -D b Q S < 0; rw [hD.swap12 Q b S]; linarith
  have hc2' : (fun p q r => -D p q r) Q a S < 0 := by show -D Q a S < 0; rw [hD.swap12 a Q S]; linarith
  have g2' : 0 < (fun p q r => -D p q r) a d m := by show 0 < -D a d m; rw [hD.swap12 d a m]; linarith
  have g5' : 0 < (fun p q r => -D p q r) c a m := by show 0 < -D c a m; rw [hD.swap12 a c m]; linarith
  -- `S` beyond `d e`
  have hSap : D S a p ≠ 0 := hnz S hS a ha p hp hSa hpa.symm hpS.symm
  obtain ⟨p5, p6, p7, p8⟩ :=
    hD.H1_in_B4 hC hI g2 g5 hQA' hSA' qB1 sB1 hc1 hc2 p1 p2 p3 p4 hSap hregp
  have hSde : D d e S < 0 := hD.Sde_of_H1 (b := b) (c := c) (m := m) (Q := Q) h6 sB1 p3 p4 p7
  by_cases hwH2 : 0 < D Q S w ∧ 0 < D S c w ∧ 0 < D c b w ∧ 0 < D b Q w
  · exfalso
    obtain ⟨k1, k2, k3, k4⟩ := hwH2
    have hSbw : (fun p q r => -D p q r) S b w ≠ 0 :=
      neg_ne_zero.mpr (hnz S hS b hb w hw hSb hwb.symm hwS.symm)
    obtain ⟨-, -, k7, -⟩ := hD'.H1_in_B4 hC' hI' g2' g5' hQA'' hSA'' qB1' sB1' hc1' hc2'
      (by show 0 < -D S Q w; rw [hD.swap12 Q S w]; linarith)
      (by show 0 < -D Q b w; rw [hD.swap12 b Q w]; linarith)
      (by show 0 < -D b c w; rw [hD.swap12 c b w]; linarith)
      (by show 0 < -D c S w; rw [hD.swap12 S c w]; linarith) hSbw (hD.inBsD_neg_iff.mpr hregw)
    have k7' : -D d c w < 0 := k7
    have hScd := hD'.Sde_of_H1 (b := a) (c := e) (m := m) (Q := Q) (a := b) (d := d) (e := c)
      (S := S) (p := w)
      (by show 0 < -D b d c; rw [hD.swap23 b c d]; linarith) sB1'
      (by show 0 < -D b c w; rw [hD.swap12 c b w]; linarith)
      (by show 0 < -D c S w; rw [hD.swap12 S c w]; linarith) k7
    have hScd' : -D d c S < 0 := hScd
    rw [hD.swap12 c d S] at hScd'
    exact hD.not_beyond_all h1 h4 h6 sA2 sB2 (by linarith) hSde sB1
  by_cases hwR2 : D S c w < 0 ∧ 0 < D Q S w ∧ 0 < D c b w
  · -- mirror of `leafH1`
    obtain ⟨k1, k2, k3⟩ := hwR2
    have hpH2 : ¬ (0 < (fun p q r => -D p q r) S Q p ∧ 0 < (fun p q r => -D p q r) Q b p ∧
        0 < (fun p q r => -D p q r) b c p ∧ 0 < (fun p q r => -D p q r) c S p) := by
      rintro ⟨k, -, -, -⟩
      have k' : 0 < -D S Q p := k
      linarith
    have hwH2' : ¬ (0 < (fun p q r => -D p q r) S Q w ∧ 0 < (fun p q r => -D p q r) Q b w ∧
        0 < (fun p q r => -D p q r) b c w ∧ 0 < (fun p q r => -D p q r) c S w) := by
      rintro ⟨j1, j2, j3, j4⟩
      have j1' : 0 < -D S Q w := j1
      have j2' : 0 < -D Q b w := j2
      have j3' : 0 < -D b c w := j3
      have j4' : 0 < -D c S w := j4
      rw [hD.swap12 Q S w] at j1'; rw [hD.swap12 b Q w] at j2'; rw [hD.swap12 c b w] at j3'
      rw [hD.swap12 S c w] at j4'
      exact hwH2 ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨v1, v2, v3, v4, v5, hv⟩ := hD'.leafH1 (hnz := fun x hx y hy z hz k1 k2 k3 =>
        neg_ne_zero.mpr (hnz x hx y hy z hz k1 k2 k3)) hb hc hQ hS hC' hI' hQA'' hSA'' qB1' sB1'
      hc1' hc2' (w1 := p) (w2 := w)
      (fun z hz => by rcases hall z hz with k | k | k | k | k | k | k | k | k | k <;> simp [k])
      hpH2 hwH2'
      ⟨w, hw, by show -D c S w < 0; rw [hD.swap12 S c w]; linarith,
        by show 0 < -D b c w; rw [hD.swap12 c b w]; linarith,
        by show 0 < -D S Q w; rw [hD.swap12 Q S w]; linarith⟩
    exact ⟨v5, v4, v3, v2, v1, hD.isHole5D_neg_gen hv⟩
  · exact hD.hard_leaf hnz ha hb hc hd he hm hQ hS hp hw hC hI huniq g1 g2 g3 g4 g5 hQA' hSA'
      qB1 qB2 sB1 sB2 hc1 hc2 hsQ p1 p2 p3 p4 hregp hregw hwH2 hwR2
      ⟨hpa, hpb, hpc, hpd, hpe, hpm, hpQ, hpS⟩ ⟨hwa, hwb, hwc, hwd, hwe, hwm, hwQ, hwS⟩ hpw hall

end Ori

/- ### `lem:region_cover` (W2, copied verbatim from `work/w2.lean`) -/

/-- Barycentric identity: the affine function `det3 u v ·` at `z`, weighted by the area of the
triangle `a b c`, is the combination of its vertex values with the sub-triangle areas. -/
lemma det3_bary (u v a b c z : ℝ²) :
    det3 u v z * det3 a b c =
      det3 u v a * det3 b c z + det3 u v b * det3 c a z + det3 u v c * det3 a b z := by
  unfold det3; ring

/- ### `lem:region_cover` -/

/-- A point of the wedge at `m` between `m → a` and `m → b` that is left of `a → b` lies in the
triangle `a b m`, hence inside the pentagon. -/
lemma inside_of_wedge {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (w1 : 0 < det3 m a x) (w2 : det3 m b x < 0) (hab : 0 < det3 a b x) :
    Inside5 a b c d e x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  have hbm : 0 < det3 b m x := by rw [det3_swap12]; linarith only [w2]
  refine ⟨hab, ?_, ?_, ?_, ?_⟩
  · have g := det3_bary b c a b m x
    rw [det3_cyc a b c, det3_self_first b c] at g
    have p1 : 0 < det3 a b c * det3 b m x := mul_pos h1 hbm
    have p2 : 0 < det3 b c m * det3 a b x := mul_pos i2 hab
    exact pos_of_mul_pos_pos' i1 (by linarith only [g, p1, p2])
  · have g := det3_bary c d a b m x
    rw [det3_cyc a c d, det3_cyc b c d] at g
    have p1 : 0 < det3 a c d * det3 b m x := mul_pos h4 hbm
    have p2 : 0 < det3 b c d * det3 m a x := mul_pos h7 w1
    have p3 : 0 < det3 c d m * det3 a b x := mul_pos i3 hab
    exact pos_of_mul_pos_pos' i1 (by linarith only [g, p1, p2, p3])
  · have g := det3_bary d e a b m x
    rw [det3_cyc a d e, det3_cyc b d e] at g
    have p1 : 0 < det3 a d e * det3 b m x := mul_pos h6 hbm
    have p2 : 0 < det3 b d e * det3 m a x := mul_pos h9 w1
    have p3 : 0 < det3 d e m * det3 a b x := mul_pos i4 hab
    exact pos_of_mul_pos_pos' i1 (by linarith only [g, p1, p2, p3])
  · have g := det3_bary e a a b m x
    rw [det3_self_second e a, det3_cyc' a b e] at g
    have p2 : 0 < det3 a b e * det3 m a x := mul_pos h3 w1
    have p3 : 0 < det3 e a m * det3 a b x := mul_pos i5 hab
    exact pos_of_mul_pos_pos' i1 (by linarith only [g, p2, p3])

/-- A point of the wedge at `m` between `m → a` and `m → b` that is not inside the pentagon is
in `A_0`. -/
lemma inA_of_wedge {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (hx : ¬ Inside5 a b c d e x) (hne : det3 a b x ≠ 0)
    (w1 : 0 < det3 m a x) (w2 : det3 m b x < 0) : InA a b m x := by
  refine ⟨by rw [det3_swap12]; linarith only [w1], ?_, w2⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact hneg
  · exact absurd (inside_of_wedge h hin w1 w2 hpos) hx

/-- The five rays from the interior point `m` to the vertices are not all on one side of a line
through `m`: `x` cannot be left of all of them (Grassmann–Plücker at `m`). -/
lemma not_all_left {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (sa : 0 < det3 m a x) (sb : 0 < det3 m b x) (sc : 0 < det3 m c x) (sd : 0 < det3 m d x)
    (se : 0 < det3 m e x) : False := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  have mab : 0 < det3 m a b := by rw [det3_cyc' a b m]; exact i1
  have mbc : 0 < det3 m b c := by rw [det3_cyc' b c m]; exact i2
  have mcd : 0 < det3 m c d := by rw [det3_cyc' c d m]; exact i3
  have mde : 0 < det3 m d e := by rw [det3_cyc' d e m]; exact i4
  have mea : 0 < det3 m e a := by rw [det3_cyc' e a m]; exact i5
  have mac : 0 < det3 m a c := by
    have g := det3_gp m a b c x
    have p1 : 0 < det3 m a b * det3 m c x := mul_pos mab sc
    have p2 : 0 < det3 m a x * det3 m b c := mul_pos sa mbc
    exact pos_of_mul_pos_pos' sb (by linarith only [g, p1, p2])
  have mad : 0 < det3 m a d := by
    have g := det3_gp m a c d x
    have p1 : 0 < det3 m a c * det3 m d x := mul_pos mac sd
    have p2 : 0 < det3 m a x * det3 m c d := mul_pos sa mcd
    exact pos_of_mul_pos_pos' sc (by linarith only [g, p1, p2])
  have mae : 0 < det3 m a e := by
    have g := det3_gp m a d e x
    have p1 : 0 < det3 m a d * det3 m e x := mul_pos mad se
    have p2 : 0 < det3 m a x * det3 m d e := mul_pos sa mde
    exact pos_of_mul_pos_pos' sd (by linarith only [g, p1, p2])
  have k : det3 m e a = -det3 m a e := det3_swap23 m a e
  linarith only [k, mea, mae]

/-- ... nor right of all of them. -/
lemma not_all_right {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (sa : det3 m a x < 0) (sb : det3 m b x < 0) (sc : det3 m c x < 0) (sd : det3 m d x < 0)
    (se : det3 m e x < 0) : False := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  have mab : 0 < det3 m a b := by rw [det3_cyc' a b m]; exact i1
  have mbc : 0 < det3 m b c := by rw [det3_cyc' b c m]; exact i2
  have mcd : 0 < det3 m c d := by rw [det3_cyc' c d m]; exact i3
  have mde : 0 < det3 m d e := by rw [det3_cyc' d e m]; exact i4
  have mea : 0 < det3 m e a := by rw [det3_cyc' e a m]; exact i5
  have mac : 0 < det3 m a c := by
    have g := det3_gp m a b c x
    have p1 : det3 m a b * det3 m c x < 0 := mul_neg_of_pos_of_neg mab sc
    have p2 : det3 m a x * det3 m b c < 0 := mul_neg_of_neg_of_pos sa mbc
    exact pos_of_mul_neg_neg' sb (by linarith only [g, p1, p2])
  have mad : 0 < det3 m a d := by
    have g := det3_gp m a c d x
    have p1 : det3 m a c * det3 m d x < 0 := mul_neg_of_pos_of_neg mac sd
    have p2 : det3 m a x * det3 m c d < 0 := mul_neg_of_neg_of_pos sa mcd
    exact pos_of_mul_neg_neg' sc (by linarith only [g, p1, p2])
  have mae : 0 < det3 m a e := by
    have g := det3_gp m a d e x
    have p1 : det3 m a d * det3 m e x < 0 := mul_neg_of_pos_of_neg mad se
    have p2 : det3 m a x * det3 m d e < 0 := mul_neg_of_neg_of_pos sa mde
    exact pos_of_mul_neg_neg' sd (by linarith only [g, p1, p2])
  have k : det3 m e a = -det3 m a e := det3_swap23 m a e
  linarith only [k, mea, mae]

/-- Every point outside the pentagon (and distinct from its vertices and from `m`) lies in one
of the five regions `A_i`: the five wedges at `m` cover the plane, and a wedge minus the
triangle `m P_i P_{i+1}` is beyond the edge `P_i P_{i+1}`. -/
theorem region_cover {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (hx : ¬ Inside5 a b c d e x)
    (hnz : ∀ u v, u ≠ v → (u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = m) →
      (v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = m) → det3 u v x ≠ 0) :
    InA a b m x ∨ InA b c m x ∨ InA c d m x ∨ InA d e m x ∨ InA e a m x := by
  have h' := h
  have hin' := hin
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin'
  have hma : m ≠ a := by rintro rfl; simp at i1
  have hmb : m ≠ b := by rintro rfl; simp at i1
  have hmc : m ≠ c := by rintro rfl; simp at i2
  have hmd : m ≠ d := by rintro rfl; simp at i3
  have hme : m ≠ e := by rintro rfl; simp at i4
  have hab : a ≠ b := by rintro rfl; simp at h1
  have hbc : b ≠ c := by rintro rfl; simp at h1
  have hcd : c ≠ d := by rintro rfl; simp at h4
  have hde : d ≠ e := by rintro rfl; simp at h6
  have hea : e ≠ a := by rintro rfl; simp at h3
  have nza := hnz m a hma (by simp) (by simp)
  have nzb := hnz m b hmb (by simp) (by simp)
  have nzc := hnz m c hmc (by simp) (by simp)
  have nzd := hnz m d hmd (by simp) (by simp)
  have nze := hnz m e hme (by simp) (by simp)
  have nab := hnz a b hab (by simp) (by simp)
  have nbc := hnz b c hbc (by simp) (by simp)
  have ncd := hnz c d hcd (by simp) (by simp)
  have nde := hnz d e hde (by simp) (by simp)
  have nea := hnz e a hea (by simp) (by simp)
  have hx1 : ¬ Inside5 b c d e a x := fun hh => hx (inside5_unrot hh)
  have hx2 : ¬ Inside5 c d e a b x := fun hh => hx1 (inside5_unrot hh)
  have hx3 : ¬ Inside5 d e a b c x := fun hh => hx2 (inside5_unrot hh)
  have hx4 : ¬ Inside5 e a b c d x := fun hh => hx3 (inside5_unrot hh)
  have r1 := conv5_rot h
  have r2 := conv5_rot r1
  have r3 := conv5_rot r2
  have r4 := conv5_rot r3
  have j1 := inside5_rot hin
  have j2 := inside5_rot j1
  have j3 := inside5_rot j2
  have j4 := inside5_rot j3
  rcases lt_or_gt_of_ne nza with sa | sa <;> rcases lt_or_gt_of_ne nzb with sb | sb <;>
    rcases lt_or_gt_of_ne nzc with sc | sc <;> rcases lt_or_gt_of_ne nzd with sd | sd <;>
    rcases lt_or_gt_of_ne nze with se | se <;>
    first
    | exact Or.inl (inA_of_wedge h hin hx nab sa sb)
    | exact Or.inr (Or.inl (inA_of_wedge r1 j1 hx1 nbc sb sc))
    | exact Or.inr (Or.inr (Or.inl (inA_of_wedge r2 j2 hx2 ncd sc sd)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (inA_of_wedge r3 j3 hx3 nde sd se))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (inA_of_wedge r4 j4 hx4 nea se sa))))
    | exact (not_all_left h hin sa sb sc sd se).elim
    | exact (not_all_right h hin sa sb sc sd se).elim

/- ### The node: distinctness bookkeeping -/

/-- A point of `A_0` is none of the vertices nor `m`. -/
lemma inA_ne {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (hx : InA a b m x) : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e ∧ x ≠ m := by
  obtain ⟨-, hx2, -⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · rw [det3_self_first] at hx2; exact lt_irrefl _ hx2
  · rw [det3_self_second] at hx2; exact lt_irrefl _ hx2
  · linarith [h.1]
  · linarith [h.2.1]
  · linarith [h.2.2.1]
  · linarith [hin.1]

lemma conv5_ne {a b c d e : ℝ²} (h : Conv5 a b c d e) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · rw [det3_self_12] at h1; exact lt_irrefl _ h1
  · rw [det3_self_first] at h1; exact lt_irrefl _ h1
  · rw [det3_self_first] at h2; exact lt_irrefl _ h2
  · rw [det3_self_first] at h3; exact lt_irrefl _ h3
  · rw [det3_self_second] at h1; exact lt_irrefl _ h1
  · rw [det3_self_second] at h2; exact lt_irrefl _ h2
  · rw [det3_self_second] at h3; exact lt_irrefl _ h3
  · rw [det3_self_second] at h4; exact lt_irrefl _ h4
  · rw [det3_self_second] at h5; exact lt_irrefl _ h5
  · rw [det3_self_second] at h6; exact lt_irrefl _ h6

lemma inside5_ne {a b c d e m : ℝ²} (hin : Inside5 a b c d e m) :
    m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d ∧ m ≠ e := by
  obtain ⟨i1, i2, i3, i4, -⟩ := hin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · rw [det3_self_first] at i1; exact lt_irrefl _ i1
  · rw [det3_self_second] at i1; exact lt_irrefl _ i1
  · rw [det3_self_second] at i2; exact lt_irrefl _ i2
  · rw [det3_self_second] at i3; exact lt_irrefl _ i3
  · rw [det3_self_second] at i4; exact lt_irrefl _ i4

/-- Ten points, eight of them known: the two others. -/
lemma two_more {P T : Finset ℝ²} (h10 : P.card = 10) (hT : T ⊆ P) (h8 : T.card = 8) :
    ∃ w1 w2, w1 ≠ w2 ∧ w1 ∈ P ∧ w2 ∈ P ∧ w1 ∉ T ∧ w2 ∉ T ∧
      ∀ z ∈ P, z ∈ T ∨ z = w1 ∨ z = w2 := by
  have hc : (P \ T).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hT
    omega
  obtain ⟨w1, w2, hne, hs⟩ := Finset.card_eq_two.mp hc
  have m1 : w1 ∈ P \ T := by rw [hs]; simp
  have m2 : w2 ∈ P \ T := by rw [hs]; simp
  refine ⟨w1, w2, hne, (Finset.mem_sdiff.mp m1).1, (Finset.mem_sdiff.mp m2).1,
    (Finset.mem_sdiff.mp m1).2, (Finset.mem_sdiff.mp m2).2, ?_⟩
  intro z hz
  by_cases hzT : z ∈ T
  · exact Or.inl hzT
  · have hz' : z ∈ P \ T := Finset.mem_sdiff.mpr ⟨hz, hzT⟩
    rw [hs] at hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    exact Or.inr hz'

/-- The cone case of the node (`S` right of `a → Q` and of `Q → b`), with the two further
points `w1 w2` of the ten-point set made explicit. Plan (brute-force checked in
`work/twoA_tree10.py`): let `H_1 = S Q a e`, `H_2 = Q S c b` (convex by `Ori.H1_convex` and
its mirror), `R_1 = {right of e → S, beyond ea, left of S → Q}`, `R_2` the mirror.
(L1) no `w_i` inside `H_1` and some `w_i ∈ R_1`: `Ori.quad_extend` on `S Q a e`.
(L2) mirror with `H_2`, `R_2`.
(L3) otherwise some `w_i` lies inside `H_1` or `H_2` (covering: every further point is in
`H_1 ∪ R_1 ∪ H_2 ∪ R_2`, needs `region_cover`); w.l.o.g. (mirror) `p ∈ H_1`, then `p ∈ B_4`,
`S` is beyond `d e`, the other point `w` is not inside `H_2` (else `S` beyond `c d` too),
and if `w ∈ R_2` then (L2). Remaining: `w ∈ B_3`: `quad_extend` on `S p e d` with `w`
beyond `d → S`; `w ∈ B_4`: `Q_4` the one nearer to `e a`, `S_4` the other; `S_4` outside the
cone at `Q_4`: `hole_case1` rotated to the edge `e a`; `S_4` right of `Q_4 → S`:
`quad_extend` on `S Q a Q_4` with `S_4` beyond `Q_4 → S`; `S_4` left of `Q_4 → S`:
`quad_extend` on `S S_4 Q_4 e` with `d` beyond `e → S`. -/
theorem cone_case (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m Q S w1 w2 : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    (hB : ∀ x ∈ P, (InA a b m x → InB e a b c m x) ∧ (InA b c m x → InB a b c d m x) ∧
      (InA c d m x → InB b c d e m x) ∧ (InA d e m x → InB c d e a m x) ∧
      (InA e a m x → InB d e a b m x))
    (hQ : Q ∈ P) (hS : S ∈ P) (hQS : Q ≠ S) (hQA : InA a b m Q) (hSA : InA a b m S)
    (htwo : ∀ z ∈ P, InA a b m z → z = Q ∨ z = S) (hsQ : det3 a b S ≤ det3 a b Q)
    (hc1 : det3 a Q S < 0) (hc2 : det3 Q b S < 0)
    (hw1 : w1 ∈ P) (hw2 : w2 ∈ P) (hw12 : w1 ≠ w2)
    (hw1T : w1 ∉ ({a, b, c, d, e, m, Q, S} : Finset ℝ²))
    (hw2T : w2 ∉ ({a, b, c, d, e, m, Q, S} : Finset ℝ²))
    (hall : ∀ z ∈ P, z ∈ ({a, b, c, d, e, m, Q, S} : Finset ℝ²) ∨ z = w1 ∨ z = w2) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  classical
  have hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → det3 x y z ≠ 0 :=
    fun x hx y hy z hz hxy hyz hxz =>
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (Finset.mem_coe.mpr hz) hxy hyz hxz
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1T hw2T
  obtain ⟨hw1a, hw1b, hw1c, hw1d, hw1e, hw1m, hw1Q, hw1S⟩ := hw1T
  obtain ⟨hw2a, hw2b, hw2c, hw2d, hw2e, hw2m, hw2Q, hw2S⟩ := hw2T
  have hall' : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = w1 ∨ z = w2 := by
    intro z hz
    rcases hall z hz with hzT | k | k
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hzT; tauto
    · simp [k]
    · simp [k]
  have hall2 : ∀ z ∈ P, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = m ∨ z = Q ∨ z = S ∨
      z = w2 ∨ z = w1 := fun z hz => by
    rcases hall' z hz with k | k | k | k | k | k | k | k | k | k <;> simp [k]
  have hallM : ∀ z ∈ P, z = b ∨ z = a ∨ z = e ∨ z = d ∨ z = c ∨ z = m ∨ z = Q ∨ z = S ∨
      z = w1 ∨ z = w2 := fun z hz => by
    rcases hall' z hz with k | k | k | k | k | k | k | k | k | k <;> simp [k]
  obtain ⟨-, qB1, qB2⟩ := (hB Q hQ).1 hQA
  obtain ⟨-, sB1, sB2⟩ := (hB S hS).1 hSA
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  have hQS : Q ≠ S := by rintro rfl; rw [det3_self_second] at hc1; exact lt_irrefl _ hc1
  have heS : e ≠ S := by rintro rfl; rw [det3_self_first] at sB1; exact lt_irrefl _ sB1
  have hQa : Q ≠ a := by rintro rfl; rw [det3_self_second] at qB1; exact lt_irrefl _ qB1
  have hSc : S ≠ c := by rintro rfl; rw [det3_self_second] at sB2; exact lt_irrefl _ sB2
  have hQb : Q ≠ b := by
    rintro rfl; have k := hQA.2.1; rw [det3_self_second] at k; exact lt_irrefl _ k
  -- every further point lies in one of `B_1, …, B_4`
  have hreg : ∀ w ∈ P, w ≠ a → w ≠ b → w ≠ c → w ≠ d → w ≠ e → w ≠ m → w ≠ Q → w ≠ S →
      Ori.InBsD det3 a b c d e m w := by
    intro w hw hwa hwb hwc hwd hwe hwm hwQ hwS
    have hnotin : ¬ Inside5 a b c d e w := fun hin' => hwm (huniq w hw hin')
    have hnz6 : ∀ u v, u ≠ v → (u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = m) →
        (v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = m) → det3 u v w ≠ 0 := by
      intro u v huv hu hv
      have hu' : u ∈ P := by rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hv' : v ∈ P := by rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have huw : u ≠ w := by
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hwa.symm, hwb.symm, hwc.symm, hwd.symm, hwe.symm, hwm.symm]
      have hvw : v ≠ w := by
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hwa.symm, hwb.symm, hwc.symm, hwd.symm, hwe.symm, hwm.symm]
      exact hnz u hu' v hv' w hw huv hvw huw
    unfold Ori.InBsD
    rcases region_cover h hin hnotin hnz6 with r | r | r | r | r
    · exfalso
      rcases htwo w hw r with k | k
      · exact hwQ k
      · exact hwS k
    · exact Or.inl ⟨r, ((hB w hw).2.1 r).2.1, ((hB w hw).2.1 r).2.2⟩
    · exact Or.inr (Or.inl ⟨r, ((hB w hw).2.2.1 r).2.1, ((hB w hw).2.2.1 r).2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨r, ((hB w hw).2.2.2.1 r).2.1, ((hB w hw).2.2.2.1 r).2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, ((hB w hw).2.2.2.2 r).2.1, ((hB w hw).2.2.2.2 r).2.2⟩))
  have hreg1 := hreg w1 hw1 hw1a hw1b hw1c hw1d hw1e hw1m hw1Q hw1S
  have hreg2 := hreg w2 hw2 hw2a hw2b hw2c hw2d hw2e hw2m hw2Q hw2S
  -- mirror data
  have hD' := ori_det3.neg
  have hnz' : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      (fun p q r => -det3 p q r) x y z ≠ 0 :=
    fun x hx y hy z hz k1 k2 k3 => neg_ne_zero.mpr (hnz x hx y hy z hz k1 k2 k3)
  have hC' : Conv5D (fun p q r => -det3 p q r) b a e d c := ori_det3.conv5D_neg_gen h
  have hI' : Inside5D (fun p q r => -det3 p q r) b a e d c m :=
    ori_det3.inside5D_neg_iff_gen.mpr hin
  have huniq' : ∀ z ∈ P, Inside5D (fun p q r => -det3 p q r) b a e d c z → z = m :=
    fun z hz hz' => huniq z hz (ori_det3.inside5D_neg_iff_gen.mp hz')
  have hQA'' := ori_det3.inAD_neg_iff_gen.mpr hQA
  have hSA'' := ori_det3.inAD_neg_iff_gen.mpr hSA
  have g1' : 0 < (fun p q r => -det3 p q r) b e m := by
    show 0 < -det3 b e m; rw [det3_swap12 e b m]; linarith
  have g2' : 0 < (fun p q r => -det3 p q r) a d m := by
    show 0 < -det3 a d m; rw [det3_swap12 d a m]; linarith
  have g3' : 0 < (fun p q r => -det3 p q r) e c m := by
    show 0 < -det3 e c m; rw [det3_swap12 c e m]; linarith
  have g4' : 0 < (fun p q r => -det3 p q r) d b m := by
    show 0 < -det3 d b m; rw [det3_swap12 b d m]; linarith
  have g5' : 0 < (fun p q r => -det3 p q r) c a m := by
    show 0 < -det3 c a m; rw [det3_swap12 a c m]; linarith
  have qB1' : (fun p q r => -det3 p q r) c b Q < 0 := by
    show -det3 c b Q < 0; rw [det3_swap12 b c Q]; linarith
  have qB2' : (fun p q r => -det3 p q r) a e Q < 0 := by
    show -det3 a e Q < 0; rw [det3_swap12 e a Q]; linarith
  have sB1' : (fun p q r => -det3 p q r) c b S < 0 := by
    show -det3 c b S < 0; rw [det3_swap12 b c S]; linarith
  have sB2' : (fun p q r => -det3 p q r) a e S < 0 := by
    show -det3 a e S < 0; rw [det3_swap12 e a S]; linarith
  have hc1' : (fun p q r => -det3 p q r) b Q S < 0 := by
    show -det3 b Q S < 0; rw [det3_swap12 Q b S]; linarith
  have hc2' : (fun p q r => -det3 p q r) Q a S < 0 := by
    show -det3 Q a S < 0; rw [det3_swap12 a Q S]; linarith
  have hsQ' : (fun p q r => -det3 p q r) b a S ≤ (fun p q r => -det3 p q r) b a Q := by
    show -det3 b a S ≤ -det3 b a Q; rw [det3_swap12 a b S, det3_swap12 a b Q]; linarith
  have hreg1' := ori_det3.inBsD_neg_iff.mpr hreg1
  have hreg2' := ori_det3.inBsD_neg_iff.mpr hreg2
  have tr : ∀ w, (0 < (fun p q r => -det3 p q r) S Q w ∧ 0 < (fun p q r => -det3 p q r) Q b w ∧
      0 < (fun p q r => -det3 p q r) b c w ∧ 0 < (fun p q r => -det3 p q r) c S w) ↔
      (0 < det3 Q S w ∧ 0 < det3 S c w ∧ 0 < det3 c b w ∧ 0 < det3 b Q w) := by
    intro w
    show (0 < -det3 S Q w ∧ 0 < -det3 Q b w ∧ 0 < -det3 b c w ∧ 0 < -det3 c S w) ↔ _
    rw [det3_swap12 Q S w, det3_swap12 b Q w, det3_swap12 c b w, det3_swap12 S c w]
    constructor
    · rintro ⟨k1, k2, k3, k4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨k1, k2, k3, k4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- dispatch
  by_cases hH1 : (0 < det3 S Q w1 ∧ 0 < det3 Q a w1 ∧ 0 < det3 a e w1 ∧ 0 < det3 e S w1) ∨
      (0 < det3 S Q w2 ∧ 0 < det3 Q a w2 ∧ 0 < det3 a e w2 ∧ 0 < det3 e S w2)
  · rcases hH1 with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩
    · exact ori_det3.dispatch_H1 hnz ha hb hc hd he hm hQ hS hw1 hw2 h hin huniq g1 g2 g3 g4 g5
        hQA hSA qB1 qB2 sB1 sB2 hc1 hc2 hsQ p1 p2 p3 p4 hreg1 hreg2
        ⟨hw1a, hw1b, hw1c, hw1d, hw1e, hw1m, hw1Q, hw1S⟩
        ⟨hw2a, hw2b, hw2c, hw2d, hw2e, hw2m, hw2Q, hw2S⟩ hw12 hall'
    · exact ori_det3.dispatch_H1 hnz ha hb hc hd he hm hQ hS hw2 hw1 h hin huniq g1 g2 g3 g4 g5
        hQA hSA qB1 qB2 sB1 sB2 hc1 hc2 hsQ p1 p2 p3 p4 hreg2 hreg1
        ⟨hw2a, hw2b, hw2c, hw2d, hw2e, hw2m, hw2Q, hw2S⟩
        ⟨hw1a, hw1b, hw1c, hw1d, hw1e, hw1m, hw1Q, hw1S⟩ hw12.symm hall2
  by_cases hH2 : (0 < det3 Q S w1 ∧ 0 < det3 S c w1 ∧ 0 < det3 c b w1 ∧ 0 < det3 b Q w1) ∨
      (0 < det3 Q S w2 ∧ 0 < det3 S c w2 ∧ 0 < det3 c b w2 ∧ 0 < det3 b Q w2)
  · rcases hH2 with k | k
    · obtain ⟨p1, p2, p3, p4⟩ := (tr w1).mpr k
      obtain ⟨v1, v2, v3, v4, v5, hv⟩ := hD'.dispatch_H1 hnz' hb ha he hd hc hm hQ hS hw1 hw2 hC'
        hI' huniq' g1' g2' g3' g4' g5' hQA'' hSA'' qB1' qB2' sB1' sB2' hc1' hc2' hsQ' p1 p2 p3 p4
        hreg1' hreg2' ⟨hw1b, hw1a, hw1e, hw1d, hw1c, hw1m, hw1Q, hw1S⟩
        ⟨hw2b, hw2a, hw2e, hw2d, hw2c, hw2m, hw2Q, hw2S⟩ hw12 hallM
      exact ⟨v5, v4, v3, v2, v1, ori_det3.isHole5D_neg_gen hv⟩
    · obtain ⟨p1, p2, p3, p4⟩ := (tr w2).mpr k
      have hallM2 : ∀ z ∈ P, z = b ∨ z = a ∨ z = e ∨ z = d ∨ z = c ∨ z = m ∨ z = Q ∨ z = S ∨
          z = w2 ∨ z = w1 := fun z hz => by
        rcases hall' z hz with k | k | k | k | k | k | k | k | k | k <;> simp [k]
      obtain ⟨v1, v2, v3, v4, v5, hv⟩ := hD'.dispatch_H1 hnz' hb ha he hd hc hm hQ hS hw2 hw1 hC'
        hI' huniq' g1' g2' g3' g4' g5' hQA'' hSA'' qB1' qB2' sB1' sB2' hc1' hc2' hsQ' p1 p2 p3 p4
        hreg2' hreg1' ⟨hw2b, hw2a, hw2e, hw2d, hw2c, hw2m, hw2Q, hw2S⟩
        ⟨hw1b, hw1a, hw1e, hw1d, hw1c, hw1m, hw1Q, hw1S⟩ hw12.symm hallM2
      exact ⟨v5, v4, v3, v2, v1, ori_det3.isHole5D_neg_gen hv⟩
  -- neither further point inside `H_1` or `H_2`: `w1` is in `R_1` or `R_2`
  have hn1 : ¬ (0 < det3 S Q w1 ∧ 0 < det3 Q a w1 ∧ 0 < det3 a e w1 ∧ 0 < det3 e S w1) :=
    fun k => hH1 (Or.inl k)
  have hn2 : ¬ (0 < det3 S Q w2 ∧ 0 < det3 Q a w2 ∧ 0 < det3 a e w2 ∧ 0 < det3 e S w2) :=
    fun k => hH1 (Or.inr k)
  have hQSw1 : det3 Q S w1 ≠ 0 := hnz Q hQ S hS w1 hw1 hQS (Ne.symm hw1S) (Ne.symm hw1Q)
  rcases lt_or_gt_of_ne hQSw1 with hlt | hgt
  · have hne1 : det3 e S w1 ≠ 0 := hnz e he S hS w1 hw1 heS (Ne.symm hw1S) (Ne.symm hw1e)
    have hne2 : det3 Q a w1 ≠ 0 := hnz Q hQ a ha w1 hw1 hQa (Ne.symm hw1a) (Ne.symm hw1Q)
    rcases ori_det3.cover_right h hin g1 g2 g3 g4 g5 hQA hSA qB1 qB2 sB1 sB2 hc1 hc2 hreg1 hlt
      hne1 hne2 with k | k
    · exact absurd k hn1
    · exact ori_det3.leafH1 hnz ha he hQ hS h hin hQA hSA qB1 sB1 hc1 hc2 hall' hn1 hn2
        ⟨w1, hw1, k⟩
  · have hne1' : (fun p q r => -det3 p q r) c S w1 ≠ 0 :=
      neg_ne_zero.mpr (hnz c hc S hS w1 hw1 hSc.symm (Ne.symm hw1S) (Ne.symm hw1c))
    have hne2' : (fun p q r => -det3 p q r) Q b w1 ≠ 0 :=
      neg_ne_zero.mpr (hnz Q hQ b hb w1 hw1 hQb (Ne.symm hw1b) (Ne.symm hw1Q))
    have hn1' := fun k => hH2 (Or.inl ((tr w1).mp k))
    have hn2' := fun k => hH2 (Or.inr ((tr w2).mp k))
    rcases hD'.cover_right hC' hI' g1' g2' g3' g4' g5' hQA'' hSA'' qB1' qB2' sB1' sB2' hc1' hc2'
      hreg1' (by show -det3 Q S w1 < 0; linarith) hne1' hne2' with k | k
    · exact absurd k hn1'
    · obtain ⟨v1, v2, v3, v4, v5, hv⟩ := hD'.leafH1 hnz' hb hc hQ hS hC' hI' hQA'' hSA'' qB1'
        sB1' hc1' hc2' hallM hn1' hn2' ⟨w1, hw1, k⟩
      exact ⟨v5, v4, v3, v2, v1, ori_det3.isHole5D_neg_gen hv⟩

/-- Harborth's "`g(5) ≤ 12`" paragraph: exactly two points `Q S` of `P` in `B_0`, every exterior
point in some `B_j`, and `|P| = 10` (so two further points of `P` lie outside `F ∪ B_0`;
with only one further point the statement is false, see `work/verify_cex.py`, 2026-12-22),
give a hole (`H_1 = S Q a e`, `H_2 = Q S c b` and the nearest further point). -/
theorem hole_of_two_in_A (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²))
    {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    (hB : ∀ x ∈ P, (InA a b m x → InB e a b c m x) ∧ (InA b c m x → InB a b c d m x) ∧
      (InA c d m x → InB b c d e m x) ∧ (InA d e m x → InB c d e a m x) ∧
      (InA e a m x → InB d e a b m x))
    {x y : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hxA : InA a b m x) (hyA : InA a b m y)
    (htwo : ∀ z ∈ P, InA a b m z → z = x ∨ z = y) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  classical
  have hnz : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → det3 x y z ≠ 0 :=
    fun x hx y hy z hz hxy hyz hxz =>
      det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (Finset.mem_coe.mpr hz) hxy hyz hxz
  have hnz' : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z → Dneg x y z ≠ 0 :=
    fun x hx y hy z hz hxy hyz hxz => neg_ne_zero.mpr (hnz x hx y hy z hz hxy hyz hxz)
  have hin' : Inside5D Dneg b a e d c m := inside5D_neg_iff.mpr hin
  have huniq' : ∀ x ∈ P, Inside5D Dneg b a e d c x → x = m :=
    fun x hx hxin => huniq x hx (inside5D_neg_iff.mp hxin)
  -- `Q` the nearer of the two to the line `a b`, `S` the other
  suffices key : ∀ Q S, Q ∈ P → S ∈ P → Q ≠ S → InA a b m Q → InA a b m S →
      (∀ z ∈ P, InA a b m z → z = Q ∨ z = S) → det3 a b S ≤ det3 a b Q →
      ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' by
    rcases le_total (det3 a b x) (det3 a b y) with hle | hle
    · exact key y x hy hx hxy.symm hyA hxA (fun z hz hzA => (htwo z hz hzA).symm) hle
    · exact key x y hx hy hxy hxA hyA htwo hle
  intro Q S hQ hS hQS hQA hSA htwo' hsQ
  obtain ⟨hQa, hQb, hQc, hQd, hQe, hQm⟩ := inA_ne h hin hQA
  obtain ⟨hSa, hSb, hSc, hSd, hSe, hSm⟩ := inA_ne h hin hSA
  have hQmax : ∀ z ∈ P, InA a b m z → det3 a b z ≤ det3 a b Q := by
    intro z hz hzA
    rcases htwo' z hz hzA with rfl | rfl
    · exact le_rfl
    · exact hsQ
  -- Case 1: `S` on the `b`-side of `a Q`: `a Q S b m` (W4's `hole_case1`)
  by_cases hc1 : 0 < det3 a Q S
  · refine ⟨a, Q, S, b, m, isHole5D_det3 ?_⟩
    refine ori_det3.hole_case1 hnz ha hb hm h hin huniq hQ hQA hQmax hS hSA hc1 ?_
    intro z hz hzA hz1
    rcases htwo' z hz hzA with rfl | rfl
    · rw [det3_self_second] at hz1; exact absurd hz1 (lt_irrefl _)
    · exact le_rfl
  -- Case 2: `S` on the `a`-side of `Q b`: mirror image
  by_cases hc2 : 0 < det3 Q b S
  · have hQmax'' : ∀ w ∈ P, InAD Dneg b a m w → Dneg b a w ≤ Dneg b a Q := by
      intro w hw hwA
      have := hQmax w hw (inAD_neg_iff.mp hwA)
      simp only [Dneg]; rw [det3_swap12 a b w, det3_swap12 a b Q]; linarith
    refine ⟨m, a, S, Q, b, isHole5D_neg ?_⟩
    refine ori_neg.hole_case1 hnz' hb ha hm (conv5D_neg h) hin' huniq' hQ
      (inAD_neg_iff.mpr hQA) hQmax'' hS (inAD_neg_iff.mpr hSA)
      (by simp only [Dneg]; rw [det3_swap12 Q b S]; linarith) ?_
    intro z hz hzA hz1
    rcases htwo' z hz (inAD_neg_iff.mp hzA) with rfl | rfl
    · simp only [Dneg] at hz1; rw [det3_self_second] at hz1; linarith
    · exact le_rfl
  -- Case 3: the cone
  push_neg at hc1 hc2
  have hc1' : det3 a Q S < 0 := lt_of_le_of_ne hc1 (hnz a ha Q hQ S hS hQa.symm hQS hSa.symm)
  have hc2' : det3 Q b S < 0 := lt_of_le_of_ne hc2 (hnz Q hQ b hb S hS hQb hSb.symm hQS)
  obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ := conv5_ne h
  obtain ⟨hma, hmb, hmc, hmd, hme⟩ := inside5_ne hin
  have hT : ({a, b, c, d, e, m, Q, S} : Finset ℝ²) ⊆ P := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h8 : ({a, b, c, d, e, m, Q, S} : Finset ℝ²).card = 8 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hae, hma.symm, hQa.symm, hSa.symm, hbc,
      hbd, hbe, hmb.symm, hQb.symm, hSb.symm, hcd, hce, hmc.symm, hQc.symm, hSc.symm, hde,
      hmd.symm, hQd.symm, hSd.symm, hme.symm, hQe.symm, hSe.symm, hQm.symm, hSm.symm, hQS]
  obtain ⟨w1, w2, hw12, hw1, hw2, hw1T, hw2T, hall⟩ := two_more h10 hT h8
  exact cone_case P hnt ha hb hc hd he hm h hin huniq hG hB hQ hS hQS hQA hSA htwo' hsQ hc1' hc2'
    hw1 hw2 hw12 hw1T hw2T hall

/- ===== from w2.lean ===== -/

/-
Worker W2 node file for the blueprint: nodes
`lem:reduce_interior`, `lem:region_cover`, `lem:hole_of_outside_B`. Statements frozen from the
blueprint; the definitions and the small sign lemmas are copied verbatim from it
(nodes `lem:det3_basic`, `lem:conv5_rot`, sign-division helpers).

Method (Harborth 1978, in orientation signs): every argument is a sign-chase through the
four-point barycentric identity `det3_bary` (an affine function evaluated at a point of a
triangle is the barycentric combination of its vertex values) and the five-point
Grassmann–Plücker relation `det3_gp`, closed by `linarith only`.

No `sorry`, `native_decide`, or extra axioms.
-/

open EuclideanGeometry Topology

/- ### Copied verbatim from Blueprint.lean (`lem:det3_basic`) -/

/- ### Copied verbatim from Blueprint.lean (pentagons in sign language, `lem:conv5_rot`) -/

/- ### W2 tools -/

/-- Four-point relation: a line cannot separate `{a, d}` from `{c, e}` when `a c d e` is a
convex quadrilateral. -/
lemma det3_four (x y a c d e : ℝ²) :
    det3 x y a * det3 c d e - det3 x y c * det3 a d e + det3 x y d * det3 a c e
      - det3 x y e * det3 a c d = 0 := by
  unfold det3; ring

/- ### `lem:region_cover` -/

/- ### `lem:reduce_interior` -/

/-- An affine function `det3 u v ·` positive at the vertex `a` and nonnegative at the other
vertices of a convex pentagon is positive strictly inside it (fan triangulation from `a`). -/
lemma inside5_affine {a b c d e z u v : ℝ²} (h : Conv5 a b c d e) (hz : Inside5 a b c d e z)
    (fa : 0 < det3 u v a) (fb : 0 ≤ det3 u v b) (fc : 0 ≤ det3 u v c) (fd : 0 ≤ det3 u v d)
    (fe : 0 ≤ det3 u v e) : 0 < det3 u v z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hz
  rcases le_or_gt (det3 a c z) 0 with hac | hac
  · have g := det3_bary u v a b c z
    have hca : 0 ≤ det3 c a z := by rw [det3_swap12]; linarith only [hac]
    have p1 : 0 < det3 u v a * det3 b c z := mul_pos fa i2
    have p2 : 0 ≤ det3 u v b * det3 c a z := mul_nonneg fb hca
    have p3 : 0 ≤ det3 u v c * det3 a b z := mul_nonneg fc i1.le
    exact pos_of_mul_pos_pos' h1 (by linarith only [g, p1, p2, p3])
  · rcases le_or_gt (det3 a d z) 0 with had | had
    · have g := det3_bary u v a c d z
      have hda : 0 ≤ det3 d a z := by rw [det3_swap12]; linarith only [had]
      have p1 : 0 < det3 u v a * det3 c d z := mul_pos fa i3
      have p2 : 0 ≤ det3 u v c * det3 d a z := mul_nonneg fc hda
      have p3 : 0 ≤ det3 u v d * det3 a c z := mul_nonneg fd hac.le
      exact pos_of_mul_pos_pos' h4 (by linarith only [g, p1, p2, p3])
    · have g := det3_bary u v a d e z
      have p1 : 0 < det3 u v a * det3 d e z := mul_pos fa i4
      have p2 : 0 ≤ det3 u v d * det3 e a z := mul_nonneg fd i5.le
      have p3 : 0 ≤ det3 u v e * det3 a d z := mul_nonneg fe had.le
      exact pos_of_mul_pos_pos' h6 (by linarith only [g, p1, p2, p3])

/-- Two interior points `x y` with three consecutive vertices `a b c` on the left of `x → y`
form the convex pentagon `x y a b c`; its interior lies inside `a b c d e` and avoids `x`. -/
lemma step_pentagon {a b c d e x y : ℝ²} (h : Conv5 a b c d e) (hx : Inside5 a b c d e x)
    (hy : Inside5 a b c d e y) (sa : 0 < det3 x y a) (sb : 0 < det3 x y b) (sc : 0 < det3 x y c) :
    Conv5 x y a b c ∧ ∀ z, Inside5 x y a b c z → Inside5 a b c d e z ∧ z ≠ x := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  obtain ⟨i1, i2, i3, i4, i5⟩ := hx
  obtain ⟨j1, j2, j3, j4, j5⟩ := hy
  -- `x`, `y` are left of `a → c`: otherwise the line `x y` would have to cut the triangle `a b c`
  have hacx : 0 < det3 a c x := by
    by_contra hc
    push Not at hc
    have g := det3_bary x y a b c x
    rw [det3_self_first] at g
    have hca : 0 ≤ det3 c a x := by rw [det3_swap12]; linarith only [hc]
    have p1 : 0 < det3 x y a * det3 b c x := mul_pos sa i2
    have p2 : 0 ≤ det3 x y b * det3 c a x := mul_nonneg sb.le hca
    have p3 : 0 < det3 x y c * det3 a b x := mul_pos sc i1
    linarith only [g, p1, p2, p3]
  have hacy : 0 < det3 a c y := by
    by_contra hc
    push Not at hc
    have g := det3_bary x y a b c y
    rw [det3_self_second] at g
    have hca : 0 ≤ det3 c a y := by rw [det3_swap12]; linarith only [hc]
    have p1 : 0 < det3 x y a * det3 b c y := mul_pos sa j2
    have p2 : 0 ≤ det3 x y b * det3 c a y := mul_nonneg sb.le hca
    have p3 : 0 < det3 x y c * det3 a b y := mul_pos sc j1
    linarith only [g, p1, p2, p3]
  have hconv : Conv5 x y a b c :=
    ⟨sa, sb, sc, by rw [det3_cyc' a b x]; exact i1, by rw [det3_cyc' a c x]; exact hacx,
      by rw [det3_cyc' b c x]; exact i2, by rw [det3_cyc' a b y]; exact j1,
      by rw [det3_cyc' a c y]; exact hacy, by rw [det3_cyc' b c y]; exact j2, h1⟩
  refine ⟨hconv, ?_⟩
  intro z hz
  have hz' := hz
  obtain ⟨k1, k2, k3, k4, k5⟩ := hz'
  refine ⟨⟨k3, k4, ?_, ?_, ?_⟩, ?_⟩
  · exact inside5_affine hconv hz i3 j3.le (by rw [det3_cyc a c d]; exact h4.le)
      (by rw [det3_cyc b c d]; exact h7.le) (by simp)
  · exact inside5_affine hconv hz i4 j4.le (by rw [det3_cyc a d e]; exact h6.le)
      (by rw [det3_cyc b d e]; exact h9.le) (by rw [det3_cyc c d e]; exact h10.le)
  · exact inside5_affine hconv hz i5 j5.le (by simp) (by rw [det3_cyc' a b e]; exact h3.le)
      (by rw [det3_cyc' a c e]; exact h5.le)
  · rintro rfl; simp at k1

/-- A line cannot have `a, d` on its left and `c, e` on its right when `a c d e` is a convex
quadrilateral (the diagonals `a d` and `c e` cross). -/
lemma no_alt {x y a c d e : ℝ²} (h1 : 0 < det3 c d e) (h2 : 0 < det3 a d e) (h3 : 0 < det3 a c e)
    (h4 : 0 < det3 a c d) (fa : 0 < det3 x y a) (fc : det3 x y c < 0) (fd : 0 < det3 x y d)
    (fe : det3 x y e < 0) : False := by
  have g := det3_four x y a c d e
  have p1 : 0 < det3 x y a * det3 c d e := mul_pos fa h1
  have p2 : det3 x y c * det3 a d e < 0 := mul_neg_of_neg_of_pos fc h2
  have p3 : 0 < det3 x y d * det3 a c e := mul_pos fd h3
  have p4 : det3 x y e * det3 a c d < 0 := mul_neg_of_neg_of_pos fe h4
  linarith only [g, p1, p2, p3, p4]

lemma no_alt' {x y a c d e : ℝ²} (h1 : 0 < det3 c d e) (h2 : 0 < det3 a d e) (h3 : 0 < det3 a c e)
    (h4 : 0 < det3 a c d) (fa : det3 x y a < 0) (fc : 0 < det3 x y c) (fd : det3 x y d < 0)
    (fe : 0 < det3 x y e) : False := by
  have g := det3_four x y a c d e
  have p1 : det3 x y a * det3 c d e < 0 := mul_neg_of_neg_of_pos fa h1
  have p2 : 0 < det3 x y c * det3 a d e := mul_pos fc h2
  have p3 : det3 x y d * det3 a c e < 0 := mul_neg_of_neg_of_pos fd h3
  have p4 : 0 < det3 x y e * det3 a c d := mul_pos fe h4
  linarith only [g, p1, p2, p3, p4]

open scoped Classical in
lemma filter_rot (P : Finset ℝ²) (a b c d e : ℝ²) :
    (P.filter fun z => Inside5 b c d e a z) = P.filter fun z => Inside5 a b c d e z := by
  apply Finset.filter_congr
  intro z _
  exact ⟨inside5_unrot, inside5_rot⟩

open scoped Classical in
/-- One descent step: the pentagon `x y a b c` has fewer interior points of `P`. -/
lemma descend {P : Finset ℝ²} {n : ℕ}
    (IH : ∀ a b c d e : ℝ², a ∈ P → b ∈ P → c ∈ P → d ∈ P → e ∈ P → Conv5 a b c d e →
      (P.filter fun z => Inside5 a b c d e z).card ≤ n →
      ∃ a' ∈ P, ∃ b' ∈ P, ∃ c' ∈ P, ∃ d' ∈ P, ∃ e' ∈ P, Conv5 a' b' c' d' e' ∧
        ∀ x ∈ P, ∀ y ∈ P, Inside5 a' b' c' d' e' x → Inside5 a' b' c' d' e' y → x = y)
    {a b c d e x y : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (h : Conv5 a b c d e) (hxin : Inside5 a b c d e x) (hyin : Inside5 a b c d e y)
    (hcard : (P.filter fun z => Inside5 a b c d e z).card ≤ n + 1)
    (sa : 0 < det3 x y a) (sb : 0 < det3 x y b) (sc : 0 < det3 x y c) :
    ∃ a' ∈ P, ∃ b' ∈ P, ∃ c' ∈ P, ∃ d' ∈ P, ∃ e' ∈ P, Conv5 a' b' c' d' e' ∧
      ∀ x ∈ P, ∀ y ∈ P, Inside5 a' b' c' d' e' x → Inside5 a' b' c' d' e' y → x = y := by
  obtain ⟨hconv, hsub⟩ := step_pentagon h hxin hyin sa sb sc
  refine IH x y a b c hx hy ha hb hc hconv ?_
  have hss : (P.filter fun z => Inside5 x y a b c z) ⊆
      (P.filter fun z => Inside5 a b c d e z).erase x := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_erase, Finset.mem_filter]
    exact ⟨(hsub z hz.2).2, hz.1, (hsub z hz.2).1⟩
  have hxmem : x ∈ P.filter fun z => Inside5 a b c d e z := Finset.mem_filter.mpr ⟨hx, hxin⟩
  have hle := Finset.card_le_card hss
  rw [Finset.card_erase_of_mem hxmem] at hle
  omega

open scoped Classical in
/-- Induction on a bound for the number of interior points. -/
lemma reduce_aux (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) (n : ℕ) :
    ∀ a b c d e : ℝ², a ∈ P → b ∈ P → c ∈ P → d ∈ P → e ∈ P → Conv5 a b c d e →
      (P.filter fun z => Inside5 a b c d e z).card ≤ n →
      ∃ a' ∈ P, ∃ b' ∈ P, ∃ c' ∈ P, ∃ d' ∈ P, ∃ e' ∈ P, Conv5 a' b' c' d' e' ∧
        ∀ x ∈ P, ∀ y ∈ P, Inside5 a' b' c' d' e' x → Inside5 a' b' c' d' e' y → x = y := by
  induction n with
  | zero =>
    intro a b c d e ha hb hc hd he h hcard
    refine ⟨a, ha, b, hb, c, hc, d, hd, e, he, h, ?_⟩
    intro x hx y hy hxin hyin
    exfalso
    have hmem : x ∈ P.filter fun z => Inside5 a b c d e z := Finset.mem_filter.mpr ⟨hx, hxin⟩
    have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  | succ n IH =>
    intro a b c d e ha hb hc hd he h hcard
    by_cases huniq : ∀ x ∈ P, ∀ y ∈ P, Inside5 a b c d e x → Inside5 a b c d e y → x = y
    · exact ⟨a, ha, b, hb, c, hc, d, hd, e, he, h, huniq⟩
    push Not at huniq
    obtain ⟨x, hx, y, hy, hxin, hyin, hxy⟩ := huniq
    have h' := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
    have hxin' := hxin
    have hyin' := hyin
    obtain ⟨i1, i2, i3, i4, i5⟩ := hxin'
    obtain ⟨j1, j2, j3, j4, j5⟩ := hyin'
    have hxa : x ≠ a := by rintro rfl; simp at i5
    have hxb : x ≠ b := by rintro rfl; simp at i1
    have hxc : x ≠ c := by rintro rfl; simp at i2
    have hxd : x ≠ d := by rintro rfl; simp at i3
    have hxe : x ≠ e := by rintro rfl; simp at i4
    have hya : y ≠ a := by rintro rfl; simp at j5
    have hyb : y ≠ b := by rintro rfl; simp at j1
    have hyc : y ≠ c := by rintro rfl; simp at j2
    have hyd : y ≠ d := by rintro rfl; simp at j3
    have hye : y ≠ e := by rintro rfl; simp at j4
    have hxP : x ∈ (P : Set ℝ²) := Finset.mem_coe.mpr hx
    have hyP : y ∈ (P : Set ℝ²) := Finset.mem_coe.mpr hy
    have nza := det3_ne_zero_of_nt hnt hxP hyP (Finset.mem_coe.mpr ha) hxy hya hxa
    have nzb := det3_ne_zero_of_nt hnt hxP hyP (Finset.mem_coe.mpr hb) hxy hyb hxb
    have nzc := det3_ne_zero_of_nt hnt hxP hyP (Finset.mem_coe.mpr hc) hxy hyc hxc
    have nzd := det3_ne_zero_of_nt hnt hxP hyP (Finset.mem_coe.mpr hd) hxy hyd hxd
    have nze := det3_ne_zero_of_nt hnt hxP hyP (Finset.mem_coe.mpr he) hxy hye hxe
    -- orientations of the rotated quadrilaterals
    have q_dea : 0 < det3 d e a := by rw [det3_cyc a d e]; exact h6
    have q_bea : 0 < det3 b e a := by rw [det3_cyc a b e]; exact h3
    have q_bda : 0 < det3 b d a := by rw [det3_cyc a b d]; exact h2
    have q_eab : 0 < det3 e a b := by rw [det3_cyc' a b e]; exact h3
    have q_cab : 0 < det3 c a b := by rw [det3_cyc' a b c]; exact h1
    have q_ceb : 0 < det3 c e b := by rw [det3_cyc b c e]; exact h8
    have q_cea : 0 < det3 c e a := by rw [det3_cyc a c e]; exact h5
    have q_dbc : 0 < det3 d b c := by rw [det3_cyc' b c d]; exact h7
    have q_dac : 0 < det3 d a c := by rw [det3_cyc' a c d]; exact h4
    have q_dab : 0 < det3 d a b := by rw [det3_cyc' a b d]; exact h2
    have q_ecd : 0 < det3 e c d := by rw [det3_cyc' c d e]; exact h10
    have q_ebd : 0 < det3 e b d := by rw [det3_cyc' b d e]; exact h9
    have q_ebc : 0 < det3 e b c := by rw [det3_cyc' b c e]; exact h8
    -- rotated pentagons and their interior-point counts
    have r1 := conv5_rot h
    have r2 := conv5_rot r1
    have r3 := conv5_rot r2
    have r4 := conv5_rot r3
    have k1 := inside5_rot hxin
    have k2 := inside5_rot k1
    have k3 := inside5_rot k2
    have k4 := inside5_rot k3
    have l1 := inside5_rot hyin
    have l2 := inside5_rot l1
    have l3 := inside5_rot l2
    have l4 := inside5_rot l3
    have c1 : (P.filter fun z => Inside5 b c d e a z).card ≤ n + 1 := by
      rw [filter_rot]; exact hcard
    have c2 : (P.filter fun z => Inside5 c d e a b z).card ≤ n + 1 := by
      rw [filter_rot, filter_rot]; exact hcard
    have c3 : (P.filter fun z => Inside5 d e a b c z).card ≤ n + 1 := by
      rw [filter_rot, filter_rot, filter_rot]; exact hcard
    have c4 : (P.filter fun z => Inside5 e a b c d z).card ≤ n + 1 := by
      rw [filter_rot, filter_rot, filter_rot, filter_rot]; exact hcard
    have ta : det3 y x a = -det3 x y a := det3_swap12 x y a
    have tb : det3 y x b = -det3 x y b := det3_swap12 x y b
    have tc : det3 y x c = -det3 x y c := det3_swap12 x y c
    have td : det3 y x d = -det3 x y d := det3_swap12 x y d
    have te : det3 y x e = -det3 x y e := det3_swap12 x y e
    rcases lt_or_gt_of_ne nza with sa | sa <;> rcases lt_or_gt_of_ne nzb with sb | sb <;>
      rcases lt_or_gt_of_ne nzc with sc | sc <;> rcases lt_or_gt_of_ne nzd with sd | sd <;>
      rcases lt_or_gt_of_ne nze with se | se <;>
      first
      | exact descend IH ha hb hc hx hy h hxin hyin hcard sa sb sc
      | exact descend IH hb hc hd hx hy r1 k1 l1 c1 sb sc sd
      | exact descend IH hc hd he hx hy r2 k2 l2 c2 sc sd se
      | exact descend IH hd he ha hx hy r3 k3 l3 c3 sd se sa
      | exact descend IH he ha hb hx hy r4 k4 l4 c4 se sa sb
      | exact descend IH ha hb hc hy hx h hyin hxin hcard (by rw [ta]; linarith only [sa])
          (by rw [tb]; linarith only [sb]) (by rw [tc]; linarith only [sc])
      | exact descend IH hb hc hd hy hx r1 l1 k1 c1 (by rw [tb]; linarith only [sb])
          (by rw [tc]; linarith only [sc]) (by rw [td]; linarith only [sd])
      | exact descend IH hc hd he hy hx r2 l2 k2 c2 (by rw [tc]; linarith only [sc])
          (by rw [td]; linarith only [sd]) (by rw [te]; linarith only [se])
      | exact descend IH hd he ha hy hx r3 l3 k3 c3 (by rw [td]; linarith only [sd])
          (by rw [te]; linarith only [se]) (by rw [ta]; linarith only [sa])
      | exact descend IH he ha hb hy hx r4 l4 k4 c4 (by rw [te]; linarith only [se])
          (by rw [ta]; linarith only [sa]) (by rw [tb]; linarith only [sb])
      | exact (no_alt h10 h6 h5 h4 sa sc sd se).elim
      | exact (no_alt q_dea q_bea q_bda h9 sb sd se sa).elim
      | exact (no_alt q_eab q_cab q_ceb q_cea sc se sa sb).elim
      | exact (no_alt h1 q_dbc q_dac q_dab sd sa sb sc).elim
      | exact (no_alt h7 q_ecd q_ebd q_ebc se sb sc sd).elim
      | exact (no_alt' h10 h6 h5 h4 sa sc sd se).elim
      | exact (no_alt' q_dea q_bea q_bda h9 sb sd se sa).elim
      | exact (no_alt' q_eab q_cab q_ceb q_cea sc se sa sb).elim
      | exact (no_alt' h1 q_dbc q_dac q_dab sd sa sb sc).elim
      | exact (no_alt' h7 q_ecd q_ebd q_ebc se sb sc sd).elim

/-- Harborth's reduction: from a convex pentagon of `P` to one with at most one point of `P`
inside. Induction on the number of interior points: with two interior points `x y`, one closed
side of the line `x y` holds three vertices (pigeonhole over `det3 x y P_i`); those three with
`x` and `y` form a convex pentagon whose interior points are interior points of the old one other
than `x, y`. -/
theorem reduce_interior (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (h : Conv5 a b c d e) :
    ∃ a' ∈ P, ∃ b' ∈ P, ∃ c' ∈ P, ∃ d' ∈ P, ∃ e' ∈ P, Conv5 a' b' c' d' e' ∧
      ∀ x ∈ P, ∀ y ∈ P, Inside5 a' b' c' d' e' x → Inside5 a' b' c' d' e' y → x = y :=
  reduce_aux P hnt _ a b c d e ha hb hc hd he h le_rfl

/- ### `lem:hole_of_outside_B` -/

/-- Affine positivity strictly inside a convex quadrilateral `p q r s` (fan from `p`). -/
lemma quad_affine {p q r s z u v : ℝ²} (hpqr : 0 < det3 p q r) (hprs : 0 < det3 p r s)
    (z1 : 0 < det3 p q z) (z2 : 0 < det3 q r z) (z3 : 0 < det3 r s z) (z4 : 0 < det3 s p z)
    (fp : 0 < det3 u v p) (fq : 0 ≤ det3 u v q) (fr : 0 ≤ det3 u v r) (fs : 0 ≤ det3 u v s) :
    0 < det3 u v z := by
  rcases le_or_gt (det3 p r z) 0 with hpr | hpr
  · have g := det3_bary u v p q r z
    have hrp : 0 ≤ det3 r p z := by rw [det3_swap12]; linarith only [hpr]
    have p1 : 0 < det3 u v p * det3 q r z := mul_pos fp z2
    have p2 : 0 ≤ det3 u v q * det3 r p z := mul_nonneg fq hrp
    have p3 : 0 ≤ det3 u v r * det3 p q z := mul_nonneg fr z1.le
    exact pos_of_mul_pos_pos' hpqr (by linarith only [g, p1, p2, p3])
  · have g := det3_bary u v p r s z
    have p1 : 0 < det3 u v p * det3 r s z := mul_pos fp z3
    have p2 : 0 ≤ det3 u v r * det3 s p z := mul_nonneg fr z4.le
    have p3 : 0 ≤ det3 u v s * det3 p r z := mul_nonneg fs hpr.le
    exact pos_of_mul_pos_pos' hprs (by linarith only [g, p1, p2, p3])

/-- A point of `A_0` left of `e → a` completes `G_4 = e a b m` to the convex pentagon
`e a x b m`. -/
lemma conv_left {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (hG : GConv a b c d e m) (hxA : InA a b m x) (hside : 0 < det3 e a x) : Conv5 e a x b m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨x1, x2, x3⟩ := hxA
  have wma : 0 < det3 m a x := by rw [det3_swap12]; linarith only [x1]
  have wbm : 0 < det3 b m x := by rw [det3_swap12]; linarith only [x3]
  have mab : 0 < det3 m a b := by rw [det3_cyc' a b m]; exact i1
  have exm : 0 < det3 e x m := by
    have g := det3_bary m e m a b x
    rw [det3_self_first] at g
    have mea : 0 < det3 m e a := by rw [det3_cyc' e a m]; exact i5
    have meb : 0 < det3 m e b := by rw [det3_cyc' e b m]; exact g5
    have p1 : 0 < det3 m e a * det3 b m x := mul_pos mea wbm
    have p2 : 0 < det3 m e b * det3 m a x := mul_pos meb wma
    have hmex : 0 < det3 m e x := pos_of_mul_pos_pos' mab (by linarith only [g, p1, p2])
    rw [det3_cyc m e x]
    exact hmex
  have exb : 0 < det3 e x b := by
    have g := det3_bary b e m a b x
    rw [det3_self_first] at g
    have bem : det3 b e m < 0 := by rw [det3_swap12]; linarith only [g5]
    have bea : 0 < det3 b e a := by rw [det3_cyc a b e]; exact h3
    have p1 : 0 < det3 b e m * det3 a b x := mul_pos_of_neg_of_neg bem x2
    have p2 : 0 < det3 b e a * det3 b m x := mul_pos bea wbm
    have hbex : 0 < det3 b e x := pos_of_mul_pos_pos' mab (by linarith only [g, p1, p2])
    rw [det3_cyc b e x]
    exact hbex
  refine ⟨hside, by rw [det3_cyc' a b e]; exact h3, i5, exb, exm, g5,
    by rw [det3_swap23]; linarith only [x2], by rw [det3_swap23]; linarith only [x1], i1,
    by rw [det3_cyc' b m x]; exact wbm⟩

/-- A point of `A_0` left of `b → c` completes `G_0 = a b c m` to the convex pentagon
`a x b c m`. -/
lemma conv_right {a b c d e m x : ℝ²} (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (hG : GConv a b c d e m) (hxA : InA a b m x) (hside : 0 < det3 b c x) : Conv5 a x b c m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨x1, x2, x3⟩ := hxA
  have wma : 0 < det3 m a x := by rw [det3_swap12]; linarith only [x1]
  have wbm : 0 < det3 b m x := by rw [det3_swap12]; linarith only [x3]
  have mab : 0 < det3 m a b := by rw [det3_cyc' a b m]; exact i1
  have xcm : 0 < det3 x c m := by
    have g := det3_bary c m m a b x
    rw [det3_self_second] at g
    have cma : 0 < det3 c m a := by rw [det3_cyc a c m]; exact g1
    have cmb : 0 < det3 c m b := by rw [det3_cyc b c m]; exact i2
    have p1 : 0 < det3 c m a * det3 b m x := mul_pos cma wbm
    have p2 : 0 < det3 c m b * det3 m a x := mul_pos cmb wma
    have hcmx : 0 < det3 c m x := pos_of_mul_pos_pos' mab (by linarith only [g, p1, p2])
    rw [det3_cyc' c m x]
    exact hcmx
  have axc : 0 < det3 a x c := by
    have g := det3_bary c a m a b x
    rw [det3_self_second] at g
    have cam : det3 c a m < 0 := by rw [det3_swap12]; linarith only [g1]
    have cab : 0 < det3 c a b := by rw [det3_cyc' a b c]; exact h1
    have p1 : 0 < det3 c a m * det3 a b x := mul_pos_of_neg_of_neg cam x2
    have p2 : 0 < det3 c a b * det3 m a x := mul_pos cab wma
    have hcax : 0 < det3 c a x := pos_of_mul_pos_pos' mab (by linarith only [g, p1, p2])
    rw [det3_cyc c a x]
    exact hcax
  refine ⟨by rw [det3_swap23]; linarith only [x2], axc, by rw [det3_swap23]; linarith only [x1],
    h1, i1, g1, by rw [det3_cyc' b c x]; exact hside, by rw [det3_cyc' b m x]; exact wbm, xcm, i2⟩

/-- Harborth: the point of `A_0 ∩ {e a · > 0}` nearest to the line `a b` completes `G_4` to the
hole `e a q b m`. -/
lemma hole_left (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    {x : ℝ²} (hx : x ∈ P) (hxA : InA a b m x) (hside : 0 < det3 e a x) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  classical
  set S := P.filter fun z => InA a b m z ∧ 0 < det3 e a z with hS
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxA, hside⟩
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S (fun z => det3 a b z) ⟨x, hxS⟩
  rw [Finset.mem_filter] at hqS
  obtain ⟨hq, hqA, hqside⟩ := hqS
  refine ⟨e, a, q, b, m, Finset.mem_coe.mpr he, Finset.mem_coe.mpr ha, Finset.mem_coe.mpr hq,
    Finset.mem_coe.mpr hb, Finset.mem_coe.mpr hm, conv_left h hin hG hqA hqside, ?_⟩
  intro z hz hzin
  have hz' : z ∈ P := Finset.mem_coe.mp hz
  obtain ⟨k1, k2, k3, k4, k5⟩ := hzin
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  have hin' := hin
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin'
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨q1, q2, q3⟩ := hqA
  have hza : z ≠ a := by rintro rfl; simp at k2
  have hzb : z ≠ b := by rintro rfl; simp at k3
  have hab : a ≠ b := by rintro rfl; simp at h1
  have nz : det3 a b z ≠ 0 :=
    det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hz hab hzb.symm hza.symm
  rcases lt_or_gt_of_ne nz with hneg | hpos
  · -- `z` lies in the triangle `a q b`: it is in the region and nearer to `a b` than `q`
    have hba : 0 < det3 b a z := by rw [det3_swap12]; linarith only [hneg]
    have D : 0 < det3 a q b := by rw [det3_swap23]; linarith only [q2]
    have hmaz : 0 < det3 m a z := by
      have g := det3_bary m a a q b z
      rw [det3_self_second] at g
      have maq : 0 < det3 m a q := by rw [det3_swap12]; linarith only [q1]
      have mab : 0 < det3 m a b := by rw [det3_cyc' a b m]; exact i1
      have p1 : 0 < det3 m a q * det3 b a z := mul_pos maq hba
      have p2 : 0 < det3 m a b * det3 a q z := mul_pos mab k2
      exact pos_of_mul_pos_pos' D (by linarith only [g, p1, p2])
    have hzA : InA a b m z :=
      ⟨by rw [det3_swap12]; linarith only [hmaz], hneg, by rw [det3_swap12]; linarith only [k4]⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz', hzA, k1⟩
    have hle := hqmax z hzS
    have g := det3_add a q b z
    have e1 : det3 a q b = -det3 a b q := det3_swap23 a b q
    have e2 : det3 b a z = -det3 a b z := det3_swap12 a b z
    linarith only [g, e1, e2, k2, k3, hle]
  · -- `z` lies in the quadrilateral `e a b m`, hence inside `F`, hence `z = m`: impossible
    have hzin : Inside5 a b c d e z := by
      refine ⟨hpos, ?_, ?_, ?_, k1⟩
      · exact quad_affine (by rw [det3_cyc' a b e]; exact h3) g5 k1 hpos k4 k5 h8
          (by rw [det3_cyc a b c]; exact h1.le) (by simp) i2.le
      · exact quad_affine (by rw [det3_cyc' a b e]; exact h3) g5 k1 hpos k4 k5 h10
          (by rw [det3_cyc a c d]; exact h4.le) (by rw [det3_cyc b c d]; exact h7.le) i3.le
      · exact quad_affine i1 (by rw [det3_cyc e a m]; exact i5) hpos k4 k5 k1
          (by rw [det3_cyc a d e]; exact h6) (by rw [det3_cyc b d e]; exact h9.le) i4.le (by simp)
    have hzm := huniq z hz' hzin
    rw [hzm] at k4
    simp at k4

/-- Harborth: the point of `A_0 ∩ {b c · > 0}` nearest to the line `a b` completes `G_0` to the
hole `a q b c m`. -/
lemma hole_right (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    {x : ℝ²} (hx : x ∈ P) (hxA : InA a b m x) (hside : 0 < det3 b c x) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  classical
  set S := P.filter fun z => InA a b m z ∧ 0 < det3 b c z with hS
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxA, hside⟩
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S (fun z => det3 a b z) ⟨x, hxS⟩
  rw [Finset.mem_filter] at hqS
  obtain ⟨hq, hqA, hqside⟩ := hqS
  refine ⟨a, q, b, c, m, Finset.mem_coe.mpr ha, Finset.mem_coe.mpr hq, Finset.mem_coe.mpr hb,
    Finset.mem_coe.mpr hc, Finset.mem_coe.mpr hm, conv_right h hin hG hqA hqside, ?_⟩
  intro z hz hzin
  have hz' : z ∈ P := Finset.mem_coe.mp hz
  obtain ⟨k1, k2, k3, k4, k5⟩ := hzin
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  have hin' := hin
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin'
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨q1, q2, q3⟩ := hqA
  have hza : z ≠ a := by rintro rfl; simp at k1
  have hzb : z ≠ b := by rintro rfl; simp at k2
  have hab : a ≠ b := by rintro rfl; simp at h1
  have nz : det3 a b z ≠ 0 :=
    det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hz hab hzb.symm hza.symm
  rcases lt_or_gt_of_ne nz with hneg | hpos
  · -- `z` lies in the triangle `a q b`: it is in the region and nearer to `a b` than `q`
    have hba : 0 < det3 b a z := by rw [det3_swap12]; linarith only [hneg]
    have D : 0 < det3 a q b := by rw [det3_swap23]; linarith only [q2]
    have hmbz : det3 m b z < 0 := by
      have g := det3_bary m b a q b z
      rw [det3_self_second] at g
      have mba : det3 m b a < 0 := by rw [det3_cyc' b a m, det3_swap12]; linarith only [i1]
      have p1 : det3 m b a * det3 q b z < 0 := mul_neg_of_neg_of_pos mba k2
      have p2 : det3 m b q * det3 b a z < 0 := mul_neg_of_neg_of_pos q3 hba
      exact neg_of_mul_neg_pos' D (by linarith only [g, p1, p2])
    have hzA : InA a b m z := ⟨by rw [det3_swap12]; linarith only [k5], hneg, hmbz⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz', hzA, k3⟩
    have hle := hqmax z hzS
    have g := det3_add a q b z
    have e1 : det3 a q b = -det3 a b q := det3_swap23 a b q
    have e2 : det3 b a z = -det3 a b z := det3_swap12 a b z
    linarith only [g, e1, e2, k1, k2, hle]
  · -- `z` lies in the quadrilateral `a b c m`, hence inside `F`, hence `z = m`: impossible
    have hzin : Inside5 a b c d e z := by
      refine ⟨hpos, k3, ?_, ?_, ?_⟩
      · exact quad_affine h1 g1 hpos k3 k4 k5 (by rw [det3_cyc a c d]; exact h4)
          (by rw [det3_cyc b c d]; exact h7.le) (by simp) i3.le
      · exact quad_affine h1 g1 hpos k3 k4 k5 (by rw [det3_cyc a d e]; exact h6)
          (by rw [det3_cyc b d e]; exact h9.le) (by rw [det3_cyc c d e]; exact h10.le) i4.le
      · exact quad_affine i2 (by rw [det3_cyc a b m]; exact i1) k3 k4 k5 hpos
          (by rw [det3_cyc' a b e]; exact h3) (by rw [det3_cyc' a c e]; exact h5.le) i5.le (by simp)
    have hzm := huniq z hz' hzin
    rw [hzm] at k4
    simp at k4

/-- Harborth: a point of `A_0` on the inner side of the extended edge `e a` (or `b c`), chosen
nearest to the line `a b`, forms with `G_4` (or `G_0`) a hole `e a x b m` (or `a x b c m`). -/
theorem hole_of_outside_B (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    {x : ℝ²} (hx : x ∈ P) (hxA : InA a b m x) (hside : 0 < det3 e a x ∨ 0 < det3 b c x) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  rcases hside with hs | hs
  · exact hole_left P hnt ha hb hc hd he hm h hin huniq hG hx hxA hs
  · exact hole_right P hnt ha hb hc hd he hm h hin huniq hG hx hxA hs

/- ===== from assembly.lean ===== -/

/-
Assembly file for the blueprint: nodes `lem:ten_hole`,
`thm:ten_mem`, `thm:target`. It is not compiled on its own: `work/assemble.py` concatenates the
blueprint's definitions, the workers' node files and this file into `work/Combined.lean`
(first declaration of each name wins; blueprint `sorry` nodes are replaced by the workers'
proofs). Everything here is pure bookkeeping over the node statements: Harborth's case analysis
on how the four points outside `F ∪ {m}` fall into the five regions `A_i`.

No `sorry`, `native_decide`, or extra axioms.
-/

open EuclideanGeometry Topology

/- ### `lem:conv5_of_ten`, proved by W3 in the imported module `W3Conv5` -/

theorem conv5_of_ten (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²)) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, ∃ e ∈ P, Conv5 a b c d e :=
  conv5_of_ten_W3 P h10 hnt

/- ### Assembly helpers -/

/-- A point of `A_0` that is not in `B_0` gives a hole (`hole_of_outside_B`). -/
lemma hB_or_hole (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m) :
    (∀ x ∈ P, InA a b m x → InB e a b c m x) ∨
      ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  by_cases hB : ∀ x ∈ P, InA a b m x → InB e a b c m x
  · exact Or.inl hB
  right
  push Not at hB
  obtain ⟨x, hx, hxA, hnB⟩ := hB
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  have ⟨x1, x2, x3⟩ := hxA
  have hxa : x ≠ a := by rintro rfl; simp at x2
  have hxb : x ≠ b := by rintro rfl; simp at x2
  have hxc : x ≠ c := by rintro rfl; linarith only [x2, h1]
  have hxe : x ≠ e := by rintro rfl; linarith only [x2, h3]
  have hab : a ≠ b := by rintro rfl; simp at h1
  have hbc : b ≠ c := by rintro rfl; simp at h1
  have hea : e ≠ a := by rintro rfl; simp at h3
  have n1 : det3 e a x ≠ 0 := det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr he)
    (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hx) hea hxa.symm hxe.symm
  have n2 : det3 b c x ≠ 0 := det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hb)
    (Finset.mem_coe.mpr hc) (Finset.mem_coe.mpr hx) hbc hxc.symm hxb.symm
  have hside : 0 < det3 e a x ∨ 0 < det3 b c x := by
    unfold InB at hnB
    push Not at hnB
    rcases lt_or_gt_of_ne n1 with hlt | hgt
    · exact Or.inr (lt_of_le_of_ne (hnB hxA hlt) (Ne.symm n2))
    · exact Or.inl hgt
  exact hole_of_outside_B P hnt ha hb hc hd he hm h hin huniq hG hx hxA hside

/-- Adjacent regions are disjoint (opposite sides of the ray `m → b`). -/
lemma inA_disj_adj {a b c m x : ℝ²} (h1 : InA a b m x) (h2 : InA b c m x) : False := by
  have k : det3 b m x = -det3 m b x := det3_swap12 m b x
  linarith only [h1.2.2, h2.1, k]

/-- Regions `A_0` and `A_2` are disjoint (Grassmann–Plücker at `m`, using `G_0` convex). -/
lemma inA_disj_skip {a b c d e m x : ℝ²} (hin : Inside5 a b c d e m) (hG : GConv a b c d e m)
    (hx : InA a b m x) (hy : InA c d m x) : False := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  have mab : 0 < det3 m a b := by rw [det3_cyc' a b m]; exact i1
  have mbc : 0 < det3 m b c := by rw [det3_cyc' b c m]; exact i2
  have mac : 0 < det3 m a c := by rw [det3_cyc' a c m]; exact g1
  have hmax : 0 < det3 m a x := by rw [det3_swap12]; linarith only [x1]
  have hmcx : 0 < det3 m c x := by rw [det3_swap12]; linarith only [y1]
  have g := det3_gp m a b c x
  have p1 : 0 < det3 m a b * det3 m c x := mul_pos mab hmcx
  have p2 : det3 m a c * det3 m b x < 0 := mul_neg_of_pos_of_neg mac x3
  have p3 : 0 < det3 m a x * det3 m b c := mul_pos hmax mbc
  linarith only [g, p1, p2, p3]

/-- Five numbers `≤ 1` summing to `4`: exactly one is `0`. -/
lemma five_sum_small (c0 c1 c2 c3 c4 : ℕ) (h : c0 + c1 + c2 + c3 + c4 = 4)
    (l0 : c0 ≤ 1) (l1 : c1 ≤ 1) (l2 : c2 ≤ 1) (l3 : c3 ≤ 1) (l4 : c4 ≤ 1) :
      (c0 = 1 ∧ c1 = 1 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 0 ∧ c0 = 1) ∨
      (c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c0 = 0 ∧ c1 = 1) ∨
      (c3 = 1 ∧ c4 = 1 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 1) ∨
      (c4 = 1 ∧ c0 = 1 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 1) := by
  omega

/-- Five natural numbers summing to `4`: one is `≥ 3`, or one is `2`, or four are `1` and one
is `0` (stated in the cyclic order used for the rotations). -/
lemma five_sum_cases (c0 c1 c2 c3 c4 : ℕ) (h : c0 + c1 + c2 + c3 + c4 = 4) :
    2 < c0 ∨ 2 < c1 ∨ 2 < c2 ∨ 2 < c3 ∨ 2 < c4 ∨
      c0 = 2 ∨ c1 = 2 ∨ c2 = 2 ∨ c3 = 2 ∨ c4 = 2 ∨
      (c0 = 1 ∧ c1 = 1 ∧ c2 = 1 ∧ c3 = 0 ∧ c4 = 1) ∨
      (c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 0 ∧ c0 = 1) ∨
      (c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c0 = 0 ∧ c1 = 1) ∨
      (c3 = 1 ∧ c4 = 1 ∧ c0 = 1 ∧ c1 = 0 ∧ c2 = 1) ∨
      (c4 = 1 ∧ c0 = 1 ∧ c1 = 1 ∧ c2 = 0 ∧ c3 = 1) := by
  by_cases a0 : 2 < c0
  · exact Or.inl a0
  by_cases a1 : 2 < c1
  · exact Or.inr (Or.inl a1)
  by_cases a2 : 2 < c2
  · exact Or.inr (Or.inr (Or.inl a2))
  by_cases a3 : 2 < c3
  · exact Or.inr (Or.inr (Or.inr (Or.inl a3)))
  by_cases a4 : 2 < c4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a4))))
  by_cases b0 : c0 = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b0)))))
  by_cases b1 : c1 = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b1))))))
  by_cases b2 : c2 = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b2)))))))
  by_cases b3 : c3 = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b3))))))))
  by_cases b4 : c4 = 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b4)))))))))
  have l0 : c0 ≤ 1 := by omega
  have l1 : c1 ≤ 1 := by omega
  have l2 : c2 ≤ 1 := by omega
  have l3 : c3 ≤ 1 := by omega
  have l4 : c4 ≤ 1 := by omega
  iterate 10 right
  exact five_sum_small c0 c1 c2 c3 c4 h l0 l1 l2 l3 l4

lemma card_eight_le (x y a b c d e m : ℝ²) : ({x, y, a, b, c, d, e, m} : Finset ℝ²).card ≤ 8 := by
  classical
  have h1 := Finset.card_insert_le x ({y, a, b, c, d, e, m} : Finset ℝ²)
  have h2 := Finset.card_insert_le y ({a, b, c, d, e, m} : Finset ℝ²)
  have h3 := Finset.card_insert_le a ({b, c, d, e, m} : Finset ℝ²)
  have h4 := Finset.card_insert_le b ({c, d, e, m} : Finset ℝ²)
  have h5 := Finset.card_insert_le c ({d, e, m} : Finset ℝ²)
  have h6 := Finset.card_insert_le d ({e, m} : Finset ℝ²)
  have h7 := Finset.card_insert_le e ({m} : Finset ℝ²)
  have h8 := Finset.card_singleton m
  omega

/-- Either all five quadrilaterals `G_i` are convex, or `m` is inside some triangle
`P_i P_{i+1} P_{i+2}` and `hole_of_inside_triangle` applies. -/
lemma gconv_or_hole (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) :
    GConv a b c d e m ∨ ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  have hin' := hin
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin'
  have hma : m ≠ a := by rintro rfl; simp at i1
  have hmb : m ≠ b := by rintro rfl; simp at i1
  have hmc : m ≠ c := by rintro rfl; simp at i2
  have hmd : m ≠ d := by rintro rfl; simp at i3
  have hme : m ≠ e := by rintro rfl; simp at i4
  have hac : a ≠ c := by rintro rfl; simp at h1
  have hbd : b ≠ d := by rintro rfl; simp at h2
  have hce : c ≠ e := by rintro rfl; simp at h5
  have hda : d ≠ a := by rintro rfl; simp at h4
  have heb : e ≠ b := by rintro rfl; simp at h3
  have mem : ∀ {z : ℝ²}, z ∈ P → z ∈ (P : Set ℝ²) := fun hz => Finset.mem_coe.mpr hz
  have nac : det3 a c m ≠ 0 := det3_ne_zero_of_nt hnt (mem ha) (mem hc) (mem hm) hac hmc.symm hma.symm
  have nbd : det3 b d m ≠ 0 := det3_ne_zero_of_nt hnt (mem hb) (mem hd) (mem hm) hbd hmd.symm hmb.symm
  have nce : det3 c e m ≠ 0 := det3_ne_zero_of_nt hnt (mem hc) (mem he) (mem hm) hce hme.symm hmc.symm
  have nda : det3 d a m ≠ 0 := det3_ne_zero_of_nt hnt (mem hd) (mem ha) (mem hm) hda hma.symm hmd.symm
  have neb : det3 e b m ≠ 0 := det3_ne_zero_of_nt hnt (mem he) (mem hb) (mem hm) heb hmb.symm hme.symm
  have u1 : ∀ x ∈ (P : Set ℝ²), Inside5 b c d e a x → x = m :=
    fun x hx hx' => huniq x (Finset.mem_coe.mp hx) (inside5_unrot hx')
  have u2 : ∀ x ∈ (P : Set ℝ²), Inside5 c d e a b x → x = m :=
    fun x hx hx' => huniq x (Finset.mem_coe.mp hx) (inside5_unrot (inside5_unrot hx'))
  have u3 : ∀ x ∈ (P : Set ℝ²), Inside5 d e a b c x → x = m :=
    fun x hx hx' => huniq x (Finset.mem_coe.mp hx) (inside5_unrot (inside5_unrot (inside5_unrot hx')))
  have u4 : ∀ x ∈ (P : Set ℝ²), Inside5 e a b c d x → x = m :=
    fun x hx hx' => huniq x (Finset.mem_coe.mp hx)
      (inside5_unrot (inside5_unrot (inside5_unrot (inside5_unrot hx'))))
  have u0 : ∀ x ∈ (P : Set ℝ²), Inside5 a b c d e x → x = m :=
    fun x hx hx' => huniq x (Finset.mem_coe.mp hx) hx'
  rcases lt_or_gt_of_ne nac with t1 | t1
  · exact Or.inr ⟨_, _, _, _, _, hole_of_inside_triangle (mem ha) (mem hb) (mem hc) (mem hd)
      (mem he) (mem hm) h hin u0 t1⟩
  rcases lt_or_gt_of_ne nbd with t2 | t2
  · exact Or.inr ⟨_, _, _, _, _, hole_of_inside_triangle (mem hb) (mem hc) (mem hd) (mem he)
      (mem ha) (mem hm) (conv5_rot h) (inside5_rot hin) u1 t2⟩
  rcases lt_or_gt_of_ne nce with t3 | t3
  · exact Or.inr ⟨_, _, _, _, _, hole_of_inside_triangle (mem hc) (mem hd) (mem he) (mem ha)
      (mem hb) (mem hm) (conv5_rot (conv5_rot h)) (inside5_rot (inside5_rot hin)) u2 t3⟩
  rcases lt_or_gt_of_ne nda with t4 | t4
  · exact Or.inr ⟨_, _, _, _, _, hole_of_inside_triangle (mem hd) (mem he) (mem ha) (mem hb)
      (mem hc) (mem hm) (conv5_rot (conv5_rot (conv5_rot h)))
      (inside5_rot (inside5_rot (inside5_rot hin))) u3 t4⟩
  rcases lt_or_gt_of_ne neb with t5 | t5
  · exact Or.inr ⟨_, _, _, _, _, hole_of_inside_triangle (mem he) (mem ha) (mem hb) (mem hc)
      (mem hd) (mem hm) (conv5_rot (conv5_rot (conv5_rot (conv5_rot h))))
      (inside5_rot (inside5_rot (inside5_rot (inside5_rot hin)))) u4 t5⟩
  exact Or.inl ⟨t1, t2, t3, t4, t5⟩

open scoped Classical in
/-- Three points of `P` in `A_0` (all of them in `B_0`): `hole_of_three_in_A`. -/
lemma case_three (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    (hB : ∀ x ∈ P, InA a b m x → InB e a b c m x)
    (h3 : 2 < (P.filter fun x => InA a b m x).card) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h3
  rw [Finset.mem_filter] at hx hy hz
  exact hole_of_three_in_A P hnt ha hb hc hd he hm h hin huniq hG hB hx.1 hy.1 hz.1 hxy hyz hxz
    hx.2 hy.2 hz.2

open scoped Classical in
/-- Exactly two points of `P` in `A_0`: `hole_of_two_in_A` (ten points leave a further point). -/
lemma case_two (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²))
    {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    (hB0 : ∀ x ∈ P, InA a b m x → InB e a b c m x)
    (hB1 : ∀ x ∈ P, InA b c m x → InB a b c d m x)
    (hB2 : ∀ x ∈ P, InA c d m x → InB b c d e m x)
    (hB3 : ∀ x ∈ P, InA d e m x → InB c d e a m x)
    (hB4 : ∀ x ∈ P, InA e a m x → InB d e a b m x)
    (h2 : (P.filter fun x => InA a b m x).card = 2) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp h2
  have hx : x ∈ P.filter fun x => InA a b m x := by rw [hR]; simp
  have hy : y ∈ P.filter fun x => InA a b m x := by rw [hR]; simp
  rw [Finset.mem_filter] at hx hy
  have htwo : ∀ z ∈ P, InA a b m z → z = x ∨ z = y := by
    intro z hz hzA
    have : z ∈ P.filter fun x => InA a b m x := Finset.mem_filter.mpr ⟨hz, hzA⟩
    rw [hR] at this
    simpa using this
  exact hole_of_two_in_A P h10 hnt ha hb hc hd he hm h hin huniq hG
    (fun x hx => ⟨hB0 x hx, hB1 x hx, hB2 x hx, hB3 x hx, hB4 x hx⟩) hx.1 hy.1 hxy hx.2 hy.2 htwo

open scoped Classical in
/-- One point in each of `A_0, A_1, A_2, A_4` and none in `A_3`: `hole_of_one_each`. -/
lemma case_one (P : Finset ℝ²) (hnt : NonTrilinear (P : Set ℝ²)) {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m)
    (hB0 : ∀ x ∈ P, InA a b m x → InB e a b c m x)
    (hB1 : ∀ x ∈ P, InA b c m x → InB a b c d m x)
    (hB2 : ∀ x ∈ P, InA c d m x → InB b c d e m x)
    (hB4 : ∀ x ∈ P, InA e a m x → InB d e a b m x)
    (c0 : (P.filter fun x => InA a b m x).card = 1)
    (c1 : (P.filter fun x => InA b c m x).card = 1)
    (c2 : (P.filter fun x => InA c d m x).card = 1)
    (c3 : (P.filter fun x => InA d e m x).card = 0)
    (c4 : (P.filter fun x => InA e a m x).card = 1) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp c0
  obtain ⟨q1, hq1⟩ := Finset.card_eq_one.mp c1
  obtain ⟨q2, hq2⟩ := Finset.card_eq_one.mp c2
  obtain ⟨q4, hq4⟩ := Finset.card_eq_one.mp c4
  have hR3 := Finset.card_eq_zero.mp c3
  have m0 : q0 ∈ P ∧ InA a b m q0 := Finset.mem_filter.mp (by rw [hq0]; simp)
  have m1 : q1 ∈ P ∧ InA b c m q1 := Finset.mem_filter.mp (by rw [hq1]; simp)
  have m2 : q2 ∈ P ∧ InA c d m q2 := Finset.mem_filter.mp (by rw [hq2]; simp)
  have m4 : q4 ∈ P ∧ InA e a m q4 := Finset.mem_filter.mp (by rw [hq4]; simp)
  have hone : ∀ x ∈ P, (InA a b m x → x = q0) ∧ (InA b c m x → x = q1) ∧
      (InA c d m x → x = q2) ∧ (InA e a m x → x = q4) ∧ ¬ InA d e m x := by
    intro x hx
    refine ⟨fun hA => ?_, fun hA => ?_, fun hA => ?_, fun hA => ?_, fun hA => ?_⟩
    · have : x ∈ P.filter fun x => InA a b m x := Finset.mem_filter.mpr ⟨hx, hA⟩
      rw [hq0] at this; simpa using this
    · have : x ∈ P.filter fun x => InA b c m x := Finset.mem_filter.mpr ⟨hx, hA⟩
      rw [hq1] at this; simpa using this
    · have : x ∈ P.filter fun x => InA c d m x := Finset.mem_filter.mpr ⟨hx, hA⟩
      rw [hq2] at this; simpa using this
    · have : x ∈ P.filter fun x => InA e a m x := Finset.mem_filter.mpr ⟨hx, hA⟩
      rw [hq4] at this; simpa using this
    · have : x ∈ P.filter fun x => InA d e m x := Finset.mem_filter.mpr ⟨hx, hA⟩
      rw [hR3] at this; simp at this
  exact hole_of_one_each P hnt ha hb hc hd he hm h hin huniq hG m0.1 m1.1 m2.1 m4.1
    (hB0 q0 m0.1 m0.2) (hB1 q1 m1.1 m1.2) (hB2 q2 m2.1 m2.2) (hB4 q4 m4.1 m4.2) hone

open scoped Classical in
/-- All `G_i` convex: the four points outside `F ∪ {m}` fall into the five disjoint regions
`A_i`; some region has three, or exactly two, or four regions have one each. -/
lemma ten_hole_gconv (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²))
    {a b c d e m : ℝ²}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P) (hm : m ∈ P)
    (h : Conv5 a b c d e) (hin : Inside5 a b c d e m)
    (huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m) (hG : GConv a b c d e m) :
    ∃ a' b' c' d' e', IsHole5 (P : Set ℝ²) a' b' c' d' e' := by
  have r1 := conv5_rot h
  have r2 := conv5_rot r1
  have r3 := conv5_rot r2
  have r4 := conv5_rot r3
  have j1 := inside5_rot hin
  have j2 := inside5_rot j1
  have j3 := inside5_rot j2
  have j4 := inside5_rot j3
  have g1 := gconv_rot hG
  have g2 := gconv_rot g1
  have g3 := gconv_rot g2
  have g4 := gconv_rot g3
  have u1 : ∀ x ∈ P, Inside5 b c d e a x → x = m := fun x hx hx' => huniq x hx (inside5_unrot hx')
  have u2 : ∀ x ∈ P, Inside5 c d e a b x → x = m := fun x hx hx' => u1 x hx (inside5_unrot hx')
  have u3 : ∀ x ∈ P, Inside5 d e a b c x → x = m := fun x hx hx' => u2 x hx (inside5_unrot hx')
  have u4 : ∀ x ∈ P, Inside5 e a b c d x → x = m := fun x hx hx' => u3 x hx (inside5_unrot hx')
  -- every region point lies in the corresponding `B_i`, or `hole_of_outside_B` finishes
  rcases hB_or_hole P hnt ha hb hc hd he hm h hin huniq hG with hB0 | hole
  swap; · exact hole
  rcases hB_or_hole P hnt hb hc hd he ha hm r1 j1 u1 g1 with hB1 | hole
  swap; · exact hole
  rcases hB_or_hole P hnt hc hd he ha hb hm r2 j2 u2 g2 with hB2 | hole
  swap; · exact hole
  rcases hB_or_hole P hnt hd he ha hb hc hm r3 j3 u3 g3 with hB3 | hole
  swap; · exact hole
  rcases hB_or_hole P hnt he ha hb hc hd hm r4 j4 u4 g4 with hB4 | hole
  swap; · exact hole
  -- the six special points
  have h' := h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h'
  have hin' := hin
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin'
  have hab : a ≠ b := by rintro rfl; simp at k1
  have hac : a ≠ c := by rintro rfl; simp at k1
  have had : a ≠ d := by rintro rfl; simp at k2
  have hae : a ≠ e := by rintro rfl; simp at k3
  have ham : a ≠ m := by rintro rfl; simp at i1
  have hbc : b ≠ c := by rintro rfl; simp at k1
  have hbd : b ≠ d := by rintro rfl; simp at k2
  have hbe : b ≠ e := by rintro rfl; simp at k3
  have hbm : b ≠ m := by rintro rfl; simp at i1
  have hcd : c ≠ d := by rintro rfl; simp at k4
  have hce : c ≠ e := by rintro rfl; simp at k5
  have hcm : c ≠ m := by rintro rfl; simp at i2
  have hde : d ≠ e := by rintro rfl; simp at k6
  have hdm : d ≠ m := by rintro rfl; simp at i3
  have hem : e ≠ m := by rintro rfl; simp at i4
  set V : Finset ℝ² := {a, b, c, d, e, m} with hV
  have hVcard : V.card = 6 := by
    simp [hV, Finset.card_insert_of_notMem, hab, hac, had, hae, ham, hbc, hbd, hbe, hbm, hcd,
      hce, hcm, hde, hdm, hem]
  have hVP : V ⊆ P := by
    intro x hx
    simp only [hV, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hO : (P \ V).card = 4 := by rw [Finset.card_sdiff_of_subset hVP, h10, hVcard]
  -- the five regions
  set R0 := P.filter fun x => InA a b m x with hR0'
  set R1 := P.filter fun x => InA b c m x with hR1'
  set R2 := P.filter fun x => InA c d m x with hR2'
  set R3 := P.filter fun x => InA d e m x with hR3'
  set R4 := P.filter fun x => InA e a m x with hR4'
  have hR0 : ∀ x, x ∈ R0 ↔ x ∈ P ∧ InA a b m x := fun x => Finset.mem_filter
  have hR1 : ∀ x, x ∈ R1 ↔ x ∈ P ∧ InA b c m x := fun x => Finset.mem_filter
  have hR2 : ∀ x, x ∈ R2 ↔ x ∈ P ∧ InA c d m x := fun x => Finset.mem_filter
  have hR3 : ∀ x, x ∈ R3 ↔ x ∈ P ∧ InA d e m x := fun x => Finset.mem_filter
  have hR4 : ∀ x, x ∈ R4 ↔ x ∈ P ∧ InA e a m x := fun x => Finset.mem_filter
  -- regions avoid the six special points
  have sub : ∀ x, x ∈ R0 ∨ x ∈ R1 ∨ x ∈ R2 ∨ x ∈ R3 ∨ x ∈ R4 → x ∈ P \ V := by
    intro x hx
    rw [Finset.mem_sdiff]
    have key : x ∈ P ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e ∧ x ≠ m := by
      rcases hx with hx | hx | hx | hx | hx
      · exact ⟨((hR0 x).mp hx).1, inA_ne h hin ((hR0 x).mp hx).2⟩
      · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inA_ne r1 j1 ((hR1 x).mp hx).2
        exact ⟨((hR1 x).mp hx).1, n5, n1, n2, n3, n4, n6⟩
      · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inA_ne r2 j2 ((hR2 x).mp hx).2
        exact ⟨((hR2 x).mp hx).1, n4, n5, n1, n2, n3, n6⟩
      · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inA_ne r3 j3 ((hR3 x).mp hx).2
        exact ⟨((hR3 x).mp hx).1, n3, n4, n5, n1, n2, n6⟩
      · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := inA_ne r4 j4 ((hR4 x).mp hx).2
        exact ⟨((hR4 x).mp hx).1, n2, n3, n4, n5, n1, n6⟩
    refine ⟨key.1, ?_⟩
    simp only [hV, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact key.2
  -- the regions cover the other four points (`region_cover`)
  have cover : P \ V ⊆ R0 ∪ R1 ∪ R2 ∪ R3 ∪ R4 := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxP, hxV⟩ := hx
    have hxV' : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e ∧ x ≠ m := by
      simp only [hV, Finset.mem_insert, Finset.mem_singleton, not_or] at hxV
      exact hxV
    obtain ⟨na, nb, nc, nd, ne', nm⟩ := hxV'
    have hxnot : ¬ Inside5 a b c d e x := fun hh => nm (huniq x hxP hh)
    have hnz : ∀ u v, u ≠ v → (u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = m) →
        (v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = m) → det3 u v x ≠ 0 := by
      intro u v huv hu hv
      have hu' : u ∈ P ∧ u ≠ x := by
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨ha, na.symm⟩, ⟨hb, nb.symm⟩, ⟨hc, nc.symm⟩, ⟨hd, nd.symm⟩, ⟨he, ne'.symm⟩,
          ⟨hm, nm.symm⟩]
      have hv' : v ∈ P ∧ v ≠ x := by
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [⟨ha, na.symm⟩, ⟨hb, nb.symm⟩, ⟨hc, nc.symm⟩, ⟨hd, nd.symm⟩, ⟨he, ne'.symm⟩,
          ⟨hm, nm.symm⟩]
      exact det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hu'.1) (Finset.mem_coe.mpr hv'.1)
        (Finset.mem_coe.mpr hxP) huv hv'.2 hu'.2
    rcases region_cover h hin hxnot hnz with r | r | r | r | r
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((hR0 x).mpr ⟨hxP, r⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ((hR1 x).mpr ⟨hxP, r⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ((hR2 x).mpr ⟨hxP, r⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hR3 x).mpr ⟨hxP, r⟩))
    · exact Finset.mem_union_right _ ((hR4 x).mpr ⟨hxP, r⟩)
  -- the regions are pairwise disjoint
  have d01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun x hx hy =>
    inA_disj_adj ((hR0 x).mp hx).2 ((hR1 x).mp hy).2
  have d2 : Disjoint (R0 ∪ R1) R2 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have y2 := ((hR2 x).mp hy).2
    rcases Finset.mem_union.mp hx with hx | hx
    · exact inA_disj_skip hin hG ((hR0 x).mp hx).2 y2
    · exact inA_disj_adj ((hR1 x).mp hx).2 y2
  have d3 : Disjoint (R0 ∪ R1 ∪ R2) R3 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have y3 := ((hR3 x).mp hy).2
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact inA_disj_skip j3 g3 y3 ((hR0 x).mp hx).2
      · exact inA_disj_skip j1 g1 ((hR1 x).mp hx).2 y3
    · exact inA_disj_adj ((hR2 x).mp hx).2 y3
  have d4 : Disjoint (R0 ∪ R1 ∪ R2 ∪ R3) R4 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have y4 := ((hR4 x).mp hy).2
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact inA_disj_adj y4 ((hR0 x).mp hx).2
        · exact inA_disj_skip j4 g4 y4 ((hR1 x).mp hx).2
      · exact inA_disj_skip j2 g2 ((hR2 x).mp hx).2 y4
    · exact inA_disj_adj ((hR3 x).mp hx).2 y4
  have hsum : (R0 ∪ R1 ∪ R2 ∪ R3 ∪ R4).card =
      R0.card + R1.card + R2.card + R3.card + R4.card := by
    rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
      Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d01]
  have hle : (R0 ∪ R1 ∪ R2 ∪ R3 ∪ R4).card ≤ 4 := by
    rw [← hO]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    exacts [sub x (Or.inl hx), sub x (Or.inr (Or.inl hx)), sub x (Or.inr (Or.inr (Or.inl hx))),
      sub x (Or.inr (Or.inr (Or.inr (Or.inl hx)))), sub x (Or.inr (Or.inr (Or.inr (Or.inr hx))))]
  have hge : 4 ≤ (R0 ∪ R1 ∪ R2 ∪ R3 ∪ R4).card := by
    rw [← hO]; exact Finset.card_le_card cover
  have hsum4 : R0.card + R1.card + R2.card + R3.card + R4.card = 4 := by
    rw [← hsum]; exact le_antisymm hle hge
  rcases five_sum_cases _ _ _ _ _ hsum4 with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
  · exact case_three P hnt ha hb hc hd he hm h hin huniq hG hB0 k
  · exact case_three P hnt hb hc hd he ha hm r1 j1 u1 g1 hB1 k
  · exact case_three P hnt hc hd he ha hb hm r2 j2 u2 g2 hB2 k
  · exact case_three P hnt hd he ha hb hc hm r3 j3 u3 g3 hB3 k
  · exact case_three P hnt he ha hb hc hd hm r4 j4 u4 g4 hB4 k
  · exact case_two P h10 hnt ha hb hc hd he hm h hin huniq hG hB0 hB1 hB2 hB3 hB4 k
  · exact case_two P h10 hnt hb hc hd he ha hm r1 j1 u1 g1 hB1 hB2 hB3 hB4 hB0 k
  · exact case_two P h10 hnt hc hd he ha hb hm r2 j2 u2 g2 hB2 hB3 hB4 hB0 hB1 k
  · exact case_two P h10 hnt hd he ha hb hc hm r3 j3 u3 g3 hB3 hB4 hB0 hB1 hB2 k
  · exact case_two P h10 hnt he ha hb hc hd hm r4 j4 u4 g4 hB4 hB0 hB1 hB2 hB3 k
  · exact case_one P hnt ha hb hc hd he hm h hin huniq hG hB0 hB1 hB2 hB4
      k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
  · exact case_one P hnt hb hc hd he ha hm r1 j1 u1 g1 hB1 hB2 hB3 hB0
      k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
  · exact case_one P hnt hc hd he ha hb hm r2 j2 u2 g2 hB2 hB3 hB4 hB1
      k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
  · exact case_one P hnt hd he ha hb hc hm r3 j3 u3 g3 hB3 hB4 hB0 hB2
      k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
  · exact case_one P hnt he ha hb hc hd hm r4 j4 u4 g4 hB4 hB0 hB1 hB3
      k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2

/-- Assembly of the case analysis: ten points in general position contain a `5`-hole. The four
points outside `F ∪ {m}` fall into the regions `A_i`; some `A_i` has three, or some has exactly
two, or four regions have one each; rotate so that the region in question is `A_0`. -/
theorem ten_hole (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²)) :
    ∃ a b c d e, IsHole5 (P : Set ℝ²) a b c d e := by
  obtain ⟨a0, ha0, b0, hb0, c0, hc0, d0, hd0, e0, he0, h0⟩ := conv5_of_ten P h10 hnt
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, h, hle1⟩ :=
    reduce_interior P hnt ha0 hb0 hc0 hd0 he0 h0
  by_cases hex : ∃ m ∈ P, Inside5 a b c d e m
  swap
  · push Not at hex
    exact ⟨a, b, c, d, e, Finset.mem_coe.mpr ha, Finset.mem_coe.mpr hb, Finset.mem_coe.mpr hc,
      Finset.mem_coe.mpr hd, Finset.mem_coe.mpr he, h, fun x hx => hex x (Finset.mem_coe.mp hx)⟩
  obtain ⟨m, hm, hin⟩ := hex
  have huniq : ∀ x ∈ P, Inside5 a b c d e x → x = m := fun x hx hxin => hle1 x hx m hm hxin hin
  rcases gconv_or_hole P hnt ha hb hc hd he hm h hin huniq with hG | hole
  · exact ten_hole_gconv P h10 hnt ha hb hc hd he hm h hin huniq hG
  · exact hole

theorem ten_mem : 10 ∈ cardSet 5 := by
  rw [cardSet, Set.mem_setOf_eq]
  intro P hP hnt
  obtain ⟨a, b, c, d, e, hh⟩ := ten_hole P hP hnt
  exact pentagon_good hh

theorem g5_of_ten_mem (h10 : 10 ∈ cardSet 5) (hlow : ∀ N < 10, N ∉ cardSet 5) :
    (cardSet 5).Nonempty ∧ g 5 = 10 := by
  refine ⟨⟨10, h10⟩, ?_⟩
  unfold g
  apply le_antisymm
  · exact Nat.sInf_le h10
  · by_contra hlt
    push Not at hlt
    have hne : (cardSet 5).Nonempty := ⟨10, h10⟩
    exact hlow _ hlt (Nat.sInf_mem hne)

theorem erdos_216_variants_g5_proof : (cardSet 5).Nonempty ∧ g 5 = 10 :=
  g5_of_ten_mem ten_mem (fun _ hN => not_mem_cardSet_five_of_lt_ten hN)

end Erdos216.G5C
