/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.HullCases
public import Erdos216G5Lean.Layers431
public import Erdos216G5Lean.Layers332R
public import Erdos216G5Lean.Layers342oR

/-!
# W3: `conv5_of_ten` — ten points in general position contain a convex pentagon

Assembly of the convex-layer case analysis: `hull_trichotomy` twice, then the sub-lemmas
`conv5_332`, `conv5_342`, `conv5_431`, `conv5_44`.
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

set_option maxHeartbeats 4000000 in
theorem zwline1_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b9 && b2 && b7 && b5 && b3 && b8 && !b6) = true → ((!b0 && b4)) = true := by
  decide +kernel

theorem zwline1 (z w p q r : ℝ²)
    (n012 : det3 z w p ≠ 0) (n013 : det3 z w q ≠ 0) (n023 : det3 z p q ≠ 0) (n123 : det3 w p q ≠ 0) (n014 : det3 z w r ≠ 0)
    (n024 : det3 z p r ≠ 0) (n124 : det3 w p r ≠ 0) (n034 : det3 z q r ≠ 0) (n134 : det3 w q r ≠ 0) (n234 : det3 p q r ≠ 0)
    (h0 : 0 < det3 p q r)
    (h1 : 0 < det3 p q z)
    (h2 : 0 < det3 q r z)
    (h3 : 0 < det3 p r z)
    (h4 : 0 < det3 p q w)
    (h5 : 0 < det3 q r w)
    (h6 : det3 p r w < 0)
    : (det3 z w p < 0 ∧ 0 < det3 z w r) := by
  have hGP := gp5_explicit z w p q r n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := zwline1_check _ _ _ _ _ _ _ _ _ _ hGP
  have q230 : det3 p q z = det3 z p q := by unfold det3; ring
  have q231 : det3 p q w = det3 w p q := by unfold det3; ring
  have q240 : det3 p r z = det3 z p r := by unfold det3; ring
  have q241 : det3 p r w = det3 w p r := by unfold det3; ring
  have q340 : det3 q r z = det3 z q r := by unfold det3; ring
  have q341 : det3 q r w = det3 w q r := by unfold det3; ring
  have f0 : decide (0 < det3 p q r) = true := decide_eq_true h0
  have f1 : decide (0 < det3 z p q) = true := decide_eq_true (by linarith only [h1, q230])
  have f2 : decide (0 < det3 z q r) = true := decide_eq_true (by linarith only [h2, q340])
  have f3 : decide (0 < det3 z p r) = true := decide_eq_true (by linarith only [h3, q240])
  have f4 : decide (0 < det3 w p q) = true := decide_eq_true (by linarith only [h4, q231])
  have f5 : decide (0 < det3 w q r) = true := decide_eq_true (by linarith only [h5, q341])
  have f6 : decide (0 < det3 w p r) = false := decide_eq_false (fun hc => by linarith only [h6, q241, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨c0_0, c0_1⟩ := hC
  exact ⟨(lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_0)) n012), of_decide_eq_true c0_1⟩

set_option maxHeartbeats 4000000 in
theorem zwline2_check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
    (b9 && b2 && !b5 && b7 && b3 && !b6 && !b8) = true → ((!b1 && b4)) = true := by
  decide +kernel

theorem zwline2 (z w p q s : ℝ²)
    (n012 : det3 z w p ≠ 0) (n013 : det3 z w q ≠ 0) (n023 : det3 z p q ≠ 0) (n123 : det3 w p q ≠ 0) (n014 : det3 z w s ≠ 0)
    (n024 : det3 z p s ≠ 0) (n124 : det3 w p s ≠ 0) (n034 : det3 z q s ≠ 0) (n134 : det3 w q s ≠ 0) (n234 : det3 p q s ≠ 0)
    (h0 : 0 < det3 p q s)
    (h1 : 0 < det3 p q z)
    (h2 : 0 < det3 s p z)
    (h3 : 0 < det3 q s z)
    (h4 : 0 < det3 p q w)
    (h5 : 0 < det3 s p w)
    (h6 : det3 q s w < 0)
    : (det3 z w q < 0 ∧ 0 < det3 z w s) := by
  have hGP := gp5_explicit z w p q s n012 n013 n023 n123 n014 n024 n124 n034 n134 n234
  have hQ := zwline2_check _ _ _ _ _ _ _ _ _ _ hGP
  have q230 : det3 p q z = det3 z p q := by unfold det3; ring
  have q231 : det3 p q w = det3 w p q := by unfold det3; ring
  have q340 : det3 q s z = det3 z q s := by unfold det3; ring
  have q341 : det3 q s w = det3 w q s := by unfold det3; ring
  have q420 : det3 s p z = -det3 z p s := by unfold det3; ring
  have q421 : det3 s p w = -det3 w p s := by unfold det3; ring
  have f0 : decide (0 < det3 p q s) = true := decide_eq_true h0
  have f1 : decide (0 < det3 z p q) = true := decide_eq_true (by linarith only [h1, q230])
  have f2 : decide (0 < det3 z p s) = false := decide_eq_false (fun hc => by linarith only [h2, q420, hc])
  have f3 : decide (0 < det3 z q s) = true := decide_eq_true (by linarith only [h3, q340])
  have f4 : decide (0 < det3 w p q) = true := decide_eq_true (by linarith only [h4, q231])
  have f5 : decide (0 < det3 w p s) = false := decide_eq_false (fun hc => by linarith only [h5, q421, hc])
  have f6 : decide (0 < det3 w q s) = false := decide_eq_false (fun hc => by linarith only [h6, q341, hc])
  have hC := hQ (by rw [f0, f1, f2, f3, f4, f5, f6]; rfl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hC
  obtain ⟨c0_0, c0_1⟩ := hC
  exact ⟨(lt_of_le_of_ne (not_lt.mp (of_decide_eq_false c0_0)) n013), of_decide_eq_true c0_1⟩

/-- Composition with an injective relabelling preserves general position (eight points). -/
lemma hD_perm8 {P : Fin 8 → ℝ²}
    (hD : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (π : Fin 8 → Fin 8) (hπ : Function.Injective π) :
    ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → det3 ((P ∘ π) i) ((P ∘ π) j) ((P ∘ π) k) ≠ 0 :=
  fun i j k hij hjk hik => hD _ _ _ (hπ.ne hij) (hπ.ne hjk) (hπ.ne hik)

lemma hD_perm98 {P : Fin 9 → ℝ²}
    (hD : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (π : Fin 8 → Fin 9) (hπ : Function.Injective π) :
    ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → det3 ((P ∘ π) i) ((P ∘ π) j) ((P ∘ π) k) ≠ 0 :=
  fun i j k hij hjk hik => hD _ _ _ (hπ.ne hij) (hπ.ne hjk) (hπ.ne hik)

lemma hD_perm9 {P : Fin 9 → ℝ²}
    (hD : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0)
    (π : Fin 9 → Fin 9) (hπ : Function.Injective π) :
    ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → det3 ((P ∘ π) i) ((P ∘ π) j) ((P ∘ π) k) ≠ 0 :=
  fun i j k hij hjk hik => hD _ _ _ (hπ.ne hij) (hπ.ne hjk) (hπ.ne hik)

/-- The `(3,3,≥2)` case: hull triangle `a b c`, inner triangle `p q r` inside it, two points
`z w` inside `p q r`. -/
theorem conv5_332 (a b c p q r z w : ℝ²)
    (hD : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k →
      det3 (![z, w, p, q, r, a, b, c] i) (![z, w, p, q, r, a, b, c] j)
        (![z, w, p, q, r, a, b, c] k) ≠ 0)
    (habc : 0 < det3 a b c) (hpa : Inside3 a b c p) (hqa : Inside3 a b c q) (hra : Inside3 a b c r)
    (hza : Inside3 a b c z) (hwa : Inside3 a b c w)
    (hpqr : 0 < det3 p q r) (hz : Inside3 p q r z) (hw : Inside3 p q r w) :
    HasConv5 ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
  have np : det3 z w p ≠ 0 := by simpa using hD 0 1 2 (by decide) (by decide) (by decide)
  have nq : det3 z w q ≠ 0 := by simpa using hD 0 1 3 (by decide) (by decide) (by decide)
  have nr : det3 z w r ≠ 0 := by simpa using hD 0 1 4 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne np with sp | sp <;> rcases lt_or_gt_of_ne nq with sq | sq <;>
    rcases lt_or_gt_of_ne nr with sr | sr
  · exact absurd ⟨sp, sq, sr⟩ (not_all_right hz.1 hz.2.1 hz.2.2)
  · have ewzpqr : ![z, w, p, q, r, a, b, c] ∘ ![1, 0, 2, 3, 4, 5, 6, 7] = ![w, z, p, q, r, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDwzpqr := hD_perm8 hD ![1, 0, 2, 3, 4, 5, 6, 7] (by decide)
    rw [ewzpqr] at hDwzpqr
    obtain ⟨σ, hσ, hconv⟩ := conv5_332n (P := ![w, z, p, q, r, a, b, c]) {
      hD := hDwzpqr
      h012 := by
        show 0 < det3 w z p
        exact (by
          have e : det3 w z p = -det3 z w p := by unfold det3; ring
          linarith only [e, sp])
      h013 := by
        show 0 < det3 w z q
        exact (by
          have e : det3 w z q = -det3 z w q := by unfold det3; ring
          linarith only [e, sq])
      h023 := by
        show 0 < det3 w p q
        exact (by
          have e : det3 w p q = det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h123 := by
        show 0 < det3 z p q
        exact (by
          have e : det3 z p q = det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h014 := by
        show det3 w z r < 0
        exact (by
          have e : det3 w z r = -det3 z w r := by unfold det3; ring
          linarith only [e, sr])
      h024 := by
        show det3 w p r < 0
        exact (by
          have e : det3 w p r = -det3 r p w := by unfold det3; ring
          linarith only [e, hw.2.2])
      h124 := by
        show det3 z p r < 0
        exact (by
          have e : det3 z p r = -det3 r p z := by unfold det3; ring
          linarith only [e, hz.2.2])
      h034 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h134 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h234 := by
        show 0 < det3 p q r
        exact hpqr
      h56_0 := by
        show 0 < det3 a b w
        exact hwa.1
      h56_1 := by
        show 0 < det3 a b z
        exact hza.1
      h56_2 := by
        show 0 < det3 a b p
        exact hpa.1
      h56_3 := by
        show 0 < det3 a b q
        exact hqa.1
      h56_4 := by
        show 0 < det3 a b r
        exact hra.1
      h75_0 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h75_1 := by
        show 0 < det3 c a z
        exact hza.2.2
      h75_2 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h75_3 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h75_4 := by
        show 0 < det3 c a r
        exact hra.2.2
      h67_0 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h67_1 := by
        show 0 < det3 b c z
        exact hza.2.1
      h67_2 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h67_3 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h67_4 := by
        show 0 < det3 b c r
        exact hra.2.1
      h567 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 8, ![w, z, p, q, r, a, b, c] i ∈ ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ewzrpq : ![z, w, p, q, r, a, b, c] ∘ ![1, 0, 4, 2, 3, 5, 6, 7] = ![w, z, r, p, q, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDwzrpq := hD_perm8 hD ![1, 0, 4, 2, 3, 5, 6, 7] (by decide)
    rw [ewzrpq] at hDwzrpq
    obtain ⟨σ, hσ, hconv⟩ := conv5_332n (P := ![w, z, r, p, q, a, b, c]) {
      hD := hDwzrpq
      h012 := by
        show 0 < det3 w z r
        exact (by
          have e : det3 w z r = -det3 z w r := by unfold det3; ring
          linarith only [e, sr])
      h013 := by
        show 0 < det3 w z p
        exact (by
          have e : det3 w z p = -det3 z w p := by unfold det3; ring
          linarith only [e, sp])
      h023 := by
        show 0 < det3 w r p
        exact (by
          have e : det3 w r p = det3 r p w := by unfold det3; ring
          linarith only [e, hw.2.2])
      h123 := by
        show 0 < det3 z r p
        exact (by
          have e : det3 z r p = det3 r p z := by unfold det3; ring
          linarith only [e, hz.2.2])
      h014 := by
        show det3 w z q < 0
        exact (by
          have e : det3 w z q = -det3 z w q := by unfold det3; ring
          linarith only [e, sq])
      h024 := by
        show det3 w r q < 0
        exact (by
          have e : det3 w r q = -det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h124 := by
        show det3 z r q < 0
        exact (by
          have e : det3 z r q = -det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h034 := by
        show 0 < det3 w p q
        exact (by
          have e : det3 w p q = det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h134 := by
        show 0 < det3 z p q
        exact (by
          have e : det3 z p q = det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h234 := by
        show 0 < det3 r p q
        exact (by
          have e : det3 r p q = det3 p q r := by unfold det3; ring
          linarith only [e, hpqr])
      h56_0 := by
        show 0 < det3 a b w
        exact hwa.1
      h56_1 := by
        show 0 < det3 a b z
        exact hza.1
      h56_2 := by
        show 0 < det3 a b r
        exact hra.1
      h56_3 := by
        show 0 < det3 a b p
        exact hpa.1
      h56_4 := by
        show 0 < det3 a b q
        exact hqa.1
      h75_0 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h75_1 := by
        show 0 < det3 c a z
        exact hza.2.2
      h75_2 := by
        show 0 < det3 c a r
        exact hra.2.2
      h75_3 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h75_4 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h67_0 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h67_1 := by
        show 0 < det3 b c z
        exact hza.2.1
      h67_2 := by
        show 0 < det3 b c r
        exact hra.2.1
      h67_3 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h67_4 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h567 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 8, ![w, z, r, p, q, a, b, c] i ∈ ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwqrp : ![z, w, p, q, r, a, b, c] ∘ ![0, 1, 3, 4, 2, 5, 6, 7] = ![z, w, q, r, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwqrp := hD_perm8 hD ![0, 1, 3, 4, 2, 5, 6, 7] (by decide)
    rw [ezwqrp] at hDzwqrp
    obtain ⟨σ, hσ, hconv⟩ := conv5_332n (P := ![z, w, q, r, p, a, b, c]) {
      hD := hDzwqrp
      h012 := by
        show 0 < det3 z w q
        exact sq
      h013 := by
        show 0 < det3 z w r
        exact sr
      h023 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h123 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h014 := by
        show det3 z w p < 0
        exact sp
      h024 := by
        show det3 z q p < 0
        exact (by
          have e : det3 z q p = -det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h124 := by
        show det3 w q p < 0
        exact (by
          have e : det3 w q p = -det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h034 := by
        show 0 < det3 z r p
        exact (by
          have e : det3 z r p = det3 r p z := by unfold det3; ring
          linarith only [e, hz.2.2])
      h134 := by
        show 0 < det3 w r p
        exact (by
          have e : det3 w r p = det3 r p w := by unfold det3; ring
          linarith only [e, hw.2.2])
      h234 := by
        show 0 < det3 q r p
        exact (by
          have e : det3 q r p = det3 p q r := by unfold det3; ring
          linarith only [e, hpqr])
      h56_0 := by
        show 0 < det3 a b z
        exact hza.1
      h56_1 := by
        show 0 < det3 a b w
        exact hwa.1
      h56_2 := by
        show 0 < det3 a b q
        exact hqa.1
      h56_3 := by
        show 0 < det3 a b r
        exact hra.1
      h56_4 := by
        show 0 < det3 a b p
        exact hpa.1
      h75_0 := by
        show 0 < det3 c a z
        exact hza.2.2
      h75_1 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h75_2 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h75_3 := by
        show 0 < det3 c a r
        exact hra.2.2
      h75_4 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h67_0 := by
        show 0 < det3 b c z
        exact hza.2.1
      h67_1 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h67_2 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h67_3 := by
        show 0 < det3 b c r
        exact hra.2.1
      h67_4 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h567 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 8, ![z, w, q, r, p, a, b, c] i ∈ ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ewzqrp : ![z, w, p, q, r, a, b, c] ∘ ![1, 0, 3, 4, 2, 5, 6, 7] = ![w, z, q, r, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDwzqrp := hD_perm8 hD ![1, 0, 3, 4, 2, 5, 6, 7] (by decide)
    rw [ewzqrp] at hDwzqrp
    obtain ⟨σ, hσ, hconv⟩ := conv5_332n (P := ![w, z, q, r, p, a, b, c]) {
      hD := hDwzqrp
      h012 := by
        show 0 < det3 w z q
        exact (by
          have e : det3 w z q = -det3 z w q := by unfold det3; ring
          linarith only [e, sq])
      h013 := by
        show 0 < det3 w z r
        exact (by
          have e : det3 w z r = -det3 z w r := by unfold det3; ring
          linarith only [e, sr])
      h023 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h123 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h014 := by
        show det3 w z p < 0
        exact (by
          have e : det3 w z p = -det3 z w p := by unfold det3; ring
          linarith only [e, sp])
      h024 := by
        show det3 w q p < 0
        exact (by
          have e : det3 w q p = -det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h124 := by
        show det3 z q p < 0
        exact (by
          have e : det3 z q p = -det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h034 := by
        show 0 < det3 w r p
        exact (by
          have e : det3 w r p = det3 r p w := by unfold det3; ring
          linarith only [e, hw.2.2])
      h134 := by
        show 0 < det3 z r p
        exact (by
          have e : det3 z r p = det3 r p z := by unfold det3; ring
          linarith only [e, hz.2.2])
      h234 := by
        show 0 < det3 q r p
        exact (by
          have e : det3 q r p = det3 p q r := by unfold det3; ring
          linarith only [e, hpqr])
      h56_0 := by
        show 0 < det3 a b w
        exact hwa.1
      h56_1 := by
        show 0 < det3 a b z
        exact hza.1
      h56_2 := by
        show 0 < det3 a b q
        exact hqa.1
      h56_3 := by
        show 0 < det3 a b r
        exact hra.1
      h56_4 := by
        show 0 < det3 a b p
        exact hpa.1
      h75_0 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h75_1 := by
        show 0 < det3 c a z
        exact hza.2.2
      h75_2 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h75_3 := by
        show 0 < det3 c a r
        exact hra.2.2
      h75_4 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h67_0 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h67_1 := by
        show 0 < det3 b c z
        exact hza.2.1
      h67_2 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h67_3 := by
        show 0 < det3 b c r
        exact hra.2.1
      h67_4 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h567 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 8, ![w, z, q, r, p, a, b, c] i ∈ ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwrpq : ![z, w, p, q, r, a, b, c] ∘ ![0, 1, 4, 2, 3, 5, 6, 7] = ![z, w, r, p, q, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwrpq := hD_perm8 hD ![0, 1, 4, 2, 3, 5, 6, 7] (by decide)
    rw [ezwrpq] at hDzwrpq
    obtain ⟨σ, hσ, hconv⟩ := conv5_332n (P := ![z, w, r, p, q, a, b, c]) {
      hD := hDzwrpq
      h012 := by
        show 0 < det3 z w r
        exact sr
      h013 := by
        show 0 < det3 z w p
        exact sp
      h023 := by
        show 0 < det3 z r p
        exact (by
          have e : det3 z r p = det3 r p z := by unfold det3; ring
          linarith only [e, hz.2.2])
      h123 := by
        show 0 < det3 w r p
        exact (by
          have e : det3 w r p = det3 r p w := by unfold det3; ring
          linarith only [e, hw.2.2])
      h014 := by
        show det3 z w q < 0
        exact sq
      h024 := by
        show det3 z r q < 0
        exact (by
          have e : det3 z r q = -det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h124 := by
        show det3 w r q < 0
        exact (by
          have e : det3 w r q = -det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h034 := by
        show 0 < det3 z p q
        exact (by
          have e : det3 z p q = det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h134 := by
        show 0 < det3 w p q
        exact (by
          have e : det3 w p q = det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h234 := by
        show 0 < det3 r p q
        exact (by
          have e : det3 r p q = det3 p q r := by unfold det3; ring
          linarith only [e, hpqr])
      h56_0 := by
        show 0 < det3 a b z
        exact hza.1
      h56_1 := by
        show 0 < det3 a b w
        exact hwa.1
      h56_2 := by
        show 0 < det3 a b r
        exact hra.1
      h56_3 := by
        show 0 < det3 a b p
        exact hpa.1
      h56_4 := by
        show 0 < det3 a b q
        exact hqa.1
      h75_0 := by
        show 0 < det3 c a z
        exact hza.2.2
      h75_1 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h75_2 := by
        show 0 < det3 c a r
        exact hra.2.2
      h75_3 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h75_4 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h67_0 := by
        show 0 < det3 b c z
        exact hza.2.1
      h67_1 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h67_2 := by
        show 0 < det3 b c r
        exact hra.2.1
      h67_3 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h67_4 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h567 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 8, ![z, w, r, p, q, a, b, c] i ∈ ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwpqr : ![z, w, p, q, r, a, b, c] ∘ ![0, 1, 2, 3, 4, 5, 6, 7] = ![z, w, p, q, r, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwpqr := hD_perm8 hD ![0, 1, 2, 3, 4, 5, 6, 7] (by decide)
    rw [ezwpqr] at hDzwpqr
    obtain ⟨σ, hσ, hconv⟩ := conv5_332n (P := ![z, w, p, q, r, a, b, c]) {
      hD := hDzwpqr
      h012 := by
        show 0 < det3 z w p
        exact sp
      h013 := by
        show 0 < det3 z w q
        exact sq
      h023 := by
        show 0 < det3 z p q
        exact (by
          have e : det3 z p q = det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h123 := by
        show 0 < det3 w p q
        exact (by
          have e : det3 w p q = det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h014 := by
        show det3 z w r < 0
        exact sr
      h024 := by
        show det3 z p r < 0
        exact (by
          have e : det3 z p r = -det3 r p z := by unfold det3; ring
          linarith only [e, hz.2.2])
      h124 := by
        show det3 w p r < 0
        exact (by
          have e : det3 w p r = -det3 r p w := by unfold det3; ring
          linarith only [e, hw.2.2])
      h034 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h134 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h234 := by
        show 0 < det3 p q r
        exact hpqr
      h56_0 := by
        show 0 < det3 a b z
        exact hza.1
      h56_1 := by
        show 0 < det3 a b w
        exact hwa.1
      h56_2 := by
        show 0 < det3 a b p
        exact hpa.1
      h56_3 := by
        show 0 < det3 a b q
        exact hqa.1
      h56_4 := by
        show 0 < det3 a b r
        exact hra.1
      h75_0 := by
        show 0 < det3 c a z
        exact hza.2.2
      h75_1 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h75_2 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h75_3 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h75_4 := by
        show 0 < det3 c a r
        exact hra.2.2
      h67_0 := by
        show 0 < det3 b c z
        exact hza.2.1
      h67_1 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h67_2 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h67_3 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h67_4 := by
        show 0 < det3 b c r
        exact hra.2.1
      h567 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 8, ![z, w, p, q, r, a, b, c] i ∈ ({a, b, c, p, q, r, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · exact absurd ⟨sp, sq, sr⟩ (not_all_left hz.1 hz.2.1 hz.2.2)

/-- The `(3,4,≥2)` case: hull triangle `a b c`, inner quadrilateral `p q r s`, two points `z w`
inside it.  Split by the sectors of `z` and `w`: a common triangle gives `conv5_332`, opposite
sectors give the normalized finite check. -/
theorem conv5_342 (a b c p q r s z w : ℝ²)
    (hD : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k →
      det3 (![z, w, p, q, r, s, a, b, c] i) (![z, w, p, q, r, s, a, b, c] j)
        (![z, w, p, q, r, s, a, b, c] k) ≠ 0)
    (habc : 0 < det3 a b c) (hpa : Inside3 a b c p) (hqa : Inside3 a b c q) (hra : Inside3 a b c r)
    (hsa : Inside3 a b c s) (hza : Inside3 a b c z) (hwa : Inside3 a b c w)
    (hconv : Conv4 p q r s) (hz : Inside4 p q r s z) (hw : Inside4 p q r s w) :
    HasConv5 ({a, b, c, p, q, r, s, z, w} : Finset ℝ²) := by
  have n1 : det3 p r z ≠ 0 := by simpa using hD 2 4 0 (by decide) (by decide) (by decide)
  have n2 : det3 q s z ≠ 0 := by simpa using hD 3 5 0 (by decide) (by decide) (by decide)
  have n3 : det3 p r w ≠ 0 := by simpa using hD 2 4 1 (by decide) (by decide) (by decide)
  have n4 : det3 q s w ≠ 0 := by simpa using hD 3 5 1 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne n1 with s1 | s1 <;> rcases lt_or_gt_of_ne n2 with s2 | s2 <;>
    rcases lt_or_gt_of_ne n3 with s3 | s3 <;> rcases lt_or_gt_of_ne n4 with s4 | s4
  · have ezwpqr : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 2, 3, 4, 6, 7, 8] = ![z, w, p, q, r, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwpqr := hD_perm98 hD ![0, 1, 2, 3, 4, 6, 7, 8] (by decide)
    rw [ezwpqr] at hDzwpqr
    have H := conv5_332 a b c p q r z w hDzwpqr habc hpa hqa hra hza hwa
      hconv.1
      ⟨hz.1, hz.2.1, (by
          have e : det3 r p z = -det3 p r z := by unfold det3; ring
          linarith only [e, s1])⟩
      ⟨hw.1, hw.2.1, (by
          have e : det3 r p w = -det3 p r w := by unfold det3; ring
          linarith only [e, s3])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwpqr : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 2, 3, 4, 6, 7, 8] = ![z, w, p, q, r, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwpqr := hD_perm98 hD ![0, 1, 2, 3, 4, 6, 7, 8] (by decide)
    rw [ezwpqr] at hDzwpqr
    have H := conv5_332 a b c p q r z w hDzwpqr habc hpa hqa hra hza hwa
      hconv.1
      ⟨hz.1, hz.2.1, (by
          have e : det3 r p z = -det3 p r z := by unfold det3; ring
          linarith only [e, s1])⟩
      ⟨hw.1, hw.2.1, (by
          have e : det3 r p w = -det3 p r w := by unfold det3; ring
          linarith only [e, s3])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwqrs : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 3, 4, 5, 6, 7, 8] = ![z, w, q, r, s, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwqrs := hD_perm98 hD ![0, 1, 3, 4, 5, 6, 7, 8] (by decide)
    rw [ezwqrs] at hDzwqrs
    have H := conv5_332 a b c q r s z w hDzwqrs habc hqa hra hsa hza hwa
      hconv.2.2.2
      ⟨hz.2.1, hz.2.2.1, (by
          have e : det3 s q z = -det3 q s z := by unfold det3; ring
          linarith only [e, s2])⟩
      ⟨hw.2.1, hw.2.2.1, (by
          have e : det3 s q w = -det3 q s w := by unfold det3; ring
          linarith only [e, s4])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ewzpqrs : ![z, w, p, q, r, s, a, b, c] ∘ ![1, 0, 2, 3, 4, 5, 6, 7, 8] = ![w, z, p, q, r, s, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDwzpqrs := hD_perm9 hD ![1, 0, 2, 3, 4, 5, 6, 7, 8] (by decide)
    rw [ewzpqrs] at hDwzpqrs
    obtain ⟨L1, L2⟩ := zwline1 w z p q r
      (by rw [show det3 w z p = -det3 z w p by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 2 (by decide) (by decide) (by decide)))
      (by rw [show det3 w z q = -det3 z w q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 3 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 2 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 3 (by decide) (by decide) (by decide))
      (by rw [show det3 w z r = -det3 z w r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 4 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 2 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 4 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 2 3 4 (by decide) (by decide) (by decide))
      hconv.1 hw.1 hw.2.1 s3
      hz.1 hz.2.1 s1
    obtain ⟨L3, L4⟩ := zwline2 w z p q s
      (by rw [show det3 w z p = -det3 z w p by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 2 (by decide) (by decide) (by decide)))
      (by rw [show det3 w z q = -det3 z w q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 3 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 2 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 3 (by decide) (by decide) (by decide))
      (by rw [show det3 w z s = -det3 z w s by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 5 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 2 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 5 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 2 3 5 (by decide) (by decide) (by decide))
      hconv.2.1 hw.1 hw.2.2.2 s4
      hz.1 hz.2.2.2 s2
    obtain ⟨σ, hσ, hconv⟩ := conv5_342n (P := ![w, z, p, q, r, s, a, b, c]) {
      hD := hDwzpqrs
      h012 := by
        show det3 w z p < 0
        exact L1
      h013 := by
        show det3 w z q < 0
        exact L3
      h023 := by
        show 0 < det3 w p q
        exact (by
          have e : det3 w p q = det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h123 := by
        show 0 < det3 z p q
        exact (by
          have e : det3 z p q = det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h014 := by
        show 0 < det3 w z r
        exact L2
      h024 := by
        show 0 < det3 w p r
        exact (by
          have e : det3 w p r = det3 p r w := by unfold det3; ring
          linarith only [e, s3])
      h124 := by
        show det3 z p r < 0
        exact (by
          have e : det3 z p r = det3 p r z := by unfold det3; ring
          linarith only [e, s1])
      h034 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h134 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h234 := by
        show 0 < det3 p q r
        exact hconv.1
      h015 := by
        show 0 < det3 w z s
        exact L4
      h025 := by
        show det3 w p s < 0
        exact (by
          have e : det3 w p s = -det3 s p w := by unfold det3; ring
          linarith only [e, hw.2.2.2])
      h125 := by
        show det3 z p s < 0
        exact (by
          have e : det3 z p s = -det3 s p z := by unfold det3; ring
          linarith only [e, hz.2.2.2])
      h035 := by
        show 0 < det3 w q s
        exact (by
          have e : det3 w q s = det3 q s w := by unfold det3; ring
          linarith only [e, s4])
      h135 := by
        show det3 z q s < 0
        exact (by
          have e : det3 z q s = det3 q s z := by unfold det3; ring
          linarith only [e, s2])
      h235 := by
        show 0 < det3 p q s
        exact hconv.2.1
      h045 := by
        show 0 < det3 w r s
        exact (by
          have e : det3 w r s = det3 r s w := by unfold det3; ring
          linarith only [e, hw.2.2.1])
      h145 := by
        show 0 < det3 z r s
        exact (by
          have e : det3 z r s = det3 r s z := by unfold det3; ring
          linarith only [e, hz.2.2.1])
      h245 := by
        show 0 < det3 p r s
        exact hconv.2.2.1
      h345 := by
        show 0 < det3 q r s
        exact hconv.2.2.2
      h67_0 := by
        show 0 < det3 a b w
        exact hwa.1
      h67_1 := by
        show 0 < det3 a b z
        exact hza.1
      h67_2 := by
        show 0 < det3 a b p
        exact hpa.1
      h67_3 := by
        show 0 < det3 a b q
        exact hqa.1
      h67_4 := by
        show 0 < det3 a b r
        exact hra.1
      h67_5 := by
        show 0 < det3 a b s
        exact hsa.1
      h86_0 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h86_1 := by
        show 0 < det3 c a z
        exact hza.2.2
      h86_2 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h86_3 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h86_4 := by
        show 0 < det3 c a r
        exact hra.2.2
      h86_5 := by
        show 0 < det3 c a s
        exact hsa.2.2
      h78_0 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h78_1 := by
        show 0 < det3 b c z
        exact hza.2.1
      h78_2 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h78_3 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h78_4 := by
        show 0 < det3 b c r
        exact hra.2.1
      h78_5 := by
        show 0 < det3 b c s
        exact hsa.2.1
      h678 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 9, ![w, z, p, q, r, s, a, b, c] i ∈ ({a, b, c, p, q, r, s, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwpqr : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 2, 3, 4, 6, 7, 8] = ![z, w, p, q, r, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwpqr := hD_perm98 hD ![0, 1, 2, 3, 4, 6, 7, 8] (by decide)
    rw [ezwpqr] at hDzwpqr
    have H := conv5_332 a b c p q r z w hDzwpqr habc hpa hqa hra hza hwa
      hconv.1
      ⟨hz.1, hz.2.1, (by
          have e : det3 r p z = -det3 p r z := by unfold det3; ring
          linarith only [e, s1])⟩
      ⟨hw.1, hw.2.1, (by
          have e : det3 r p w = -det3 p r w := by unfold det3; ring
          linarith only [e, s3])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwpqr : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 2, 3, 4, 6, 7, 8] = ![z, w, p, q, r, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwpqr := hD_perm98 hD ![0, 1, 2, 3, 4, 6, 7, 8] (by decide)
    rw [ezwpqr] at hDzwpqr
    have H := conv5_332 a b c p q r z w hDzwpqr habc hpa hqa hra hza hwa
      hconv.1
      ⟨hz.1, hz.2.1, (by
          have e : det3 r p z = -det3 p r z := by unfold det3; ring
          linarith only [e, s1])⟩
      ⟨hw.1, hw.2.1, (by
          have e : det3 r p w = -det3 p r w := by unfold det3; ring
          linarith only [e, s3])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwqrsp : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 3, 4, 5, 2, 6, 7, 8] = ![z, w, q, r, s, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwqrsp := hD_perm9 hD ![0, 1, 3, 4, 5, 2, 6, 7, 8] (by decide)
    rw [ezwqrsp] at hDzwqrsp
    obtain ⟨L1, L2⟩ := zwline1 z w q r s
      (by simpa using hD 0 1 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 4 5 (by decide) (by decide) (by decide))
      (by simpa using hD 1 4 5 (by decide) (by decide) (by decide))
      (by simpa using hD 3 4 5 (by decide) (by decide) (by decide))
      hconv.2.2.2 hz.2.1 hz.2.2.1 s2
      hw.2.1 hw.2.2.1 s4
    obtain ⟨L3, L4⟩ := zwline2 z w q r p
      (by simpa using hD 0 1 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 2 (by decide) (by decide) (by decide))
      (by rw [show det3 z q p = -det3 z p q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 2 3 (by decide) (by decide) (by decide)))
      (by rw [show det3 w q p = -det3 w p q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 1 2 3 (by decide) (by decide) (by decide)))
      (by rw [show det3 z r p = -det3 z p r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 2 4 (by decide) (by decide) (by decide)))
      (by rw [show det3 w r p = -det3 w p r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 1 2 4 (by decide) (by decide) (by decide)))
      (by rw [show det3 q r p = det3 p q r by unfold det3; ring]; simpa using hD 2 3 4 (by decide) (by decide) (by decide))
      (by
        have e : det3 q r p = det3 p q r := by unfold det3; ring
        linarith only [e, hconv.1]) hz.2.1 hz.1 (by
        have e : det3 r p z = -det3 p r z := by unfold det3; ring
        linarith only [e, s1])
      hw.2.1 hw.1 (by
        have e : det3 r p w = -det3 p r w := by unfold det3; ring
        linarith only [e, s3])
    obtain ⟨σ, hσ, hconv⟩ := conv5_342n (P := ![z, w, q, r, s, p, a, b, c]) {
      hD := hDzwqrsp
      h012 := by
        show det3 z w q < 0
        exact L1
      h013 := by
        show det3 z w r < 0
        exact L3
      h023 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h123 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h014 := by
        show 0 < det3 z w s
        exact L2
      h024 := by
        show 0 < det3 z q s
        exact (by
          have e : det3 z q s = det3 q s z := by unfold det3; ring
          linarith only [e, s2])
      h124 := by
        show det3 w q s < 0
        exact (by
          have e : det3 w q s = det3 q s w := by unfold det3; ring
          linarith only [e, s4])
      h034 := by
        show 0 < det3 z r s
        exact (by
          have e : det3 z r s = det3 r s z := by unfold det3; ring
          linarith only [e, hz.2.2.1])
      h134 := by
        show 0 < det3 w r s
        exact (by
          have e : det3 w r s = det3 r s w := by unfold det3; ring
          linarith only [e, hw.2.2.1])
      h234 := by
        show 0 < det3 q r s
        exact hconv.2.2.2
      h015 := by
        show 0 < det3 z w p
        exact L4
      h025 := by
        show det3 z q p < 0
        exact (by
          have e : det3 z q p = -det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h125 := by
        show det3 w q p < 0
        exact (by
          have e : det3 w q p = -det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h035 := by
        show 0 < det3 z r p
        exact (by
          have e : det3 z r p = -det3 p r z := by unfold det3; ring
          linarith only [e, s1])
      h135 := by
        show det3 w r p < 0
        exact (by
          have e : det3 w r p = -det3 p r w := by unfold det3; ring
          linarith only [e, s3])
      h235 := by
        show 0 < det3 q r p
        exact (by
          have e : det3 q r p = det3 p q r := by unfold det3; ring
          linarith only [e, hconv.1])
      h045 := by
        show 0 < det3 z s p
        exact (by
          have e : det3 z s p = det3 s p z := by unfold det3; ring
          linarith only [e, hz.2.2.2])
      h145 := by
        show 0 < det3 w s p
        exact (by
          have e : det3 w s p = det3 s p w := by unfold det3; ring
          linarith only [e, hw.2.2.2])
      h245 := by
        show 0 < det3 q s p
        exact (by
          have e : det3 q s p = det3 p q s := by unfold det3; ring
          linarith only [e, hconv.2.1])
      h345 := by
        show 0 < det3 r s p
        exact (by
          have e : det3 r s p = det3 p r s := by unfold det3; ring
          linarith only [e, hconv.2.2.1])
      h67_0 := by
        show 0 < det3 a b z
        exact hza.1
      h67_1 := by
        show 0 < det3 a b w
        exact hwa.1
      h67_2 := by
        show 0 < det3 a b q
        exact hqa.1
      h67_3 := by
        show 0 < det3 a b r
        exact hra.1
      h67_4 := by
        show 0 < det3 a b s
        exact hsa.1
      h67_5 := by
        show 0 < det3 a b p
        exact hpa.1
      h86_0 := by
        show 0 < det3 c a z
        exact hza.2.2
      h86_1 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h86_2 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h86_3 := by
        show 0 < det3 c a r
        exact hra.2.2
      h86_4 := by
        show 0 < det3 c a s
        exact hsa.2.2
      h86_5 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h78_0 := by
        show 0 < det3 b c z
        exact hza.2.1
      h78_1 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h78_2 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h78_3 := by
        show 0 < det3 b c r
        exact hra.2.1
      h78_4 := by
        show 0 < det3 b c s
        exact hsa.2.1
      h78_5 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h678 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 9, ![z, w, q, r, s, p, a, b, c] i ∈ ({a, b, c, p, q, r, s, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwspq : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 5, 2, 3, 6, 7, 8] = ![z, w, s, p, q, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwspq := hD_perm98 hD ![0, 1, 5, 2, 3, 6, 7, 8] (by decide)
    rw [ezwspq] at hDzwspq
    have H := conv5_332 a b c s p q z w hDzwspq habc hsa hpa hqa hza hwa
      (by
        have e : det3 s p q = det3 p q s := by unfold det3; ring
        linarith only [e, hconv.2.1])
      ⟨hz.2.2.2, hz.1, s2⟩
      ⟨hw.2.2.2, hw.1, s4⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwqrs : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 3, 4, 5, 6, 7, 8] = ![z, w, q, r, s, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwqrs := hD_perm98 hD ![0, 1, 3, 4, 5, 6, 7, 8] (by decide)
    rw [ezwqrs] at hDzwqrs
    have H := conv5_332 a b c q r s z w hDzwqrs habc hqa hra hsa hza hwa
      hconv.2.2.2
      ⟨hz.2.1, hz.2.2.1, (by
          have e : det3 s q z = -det3 q s z := by unfold det3; ring
          linarith only [e, s2])⟩
      ⟨hw.2.1, hw.2.2.1, (by
          have e : det3 s q w = -det3 q s w := by unfold det3; ring
          linarith only [e, s4])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ewzqrsp : ![z, w, p, q, r, s, a, b, c] ∘ ![1, 0, 3, 4, 5, 2, 6, 7, 8] = ![w, z, q, r, s, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDwzqrsp := hD_perm9 hD ![1, 0, 3, 4, 5, 2, 6, 7, 8] (by decide)
    rw [ewzqrsp] at hDwzqrsp
    obtain ⟨L1, L2⟩ := zwline1 w z q r s
      (by rw [show det3 w z q = -det3 z w q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 3 (by decide) (by decide) (by decide)))
      (by rw [show det3 w z r = -det3 z w r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 4 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 4 (by decide) (by decide) (by decide))
      (by rw [show det3 w z s = -det3 z w s by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 5 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 1 4 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 4 5 (by decide) (by decide) (by decide))
      (by simpa using hD 3 4 5 (by decide) (by decide) (by decide))
      hconv.2.2.2 hw.2.1 hw.2.2.1 s4
      hz.2.1 hz.2.2.1 s2
    obtain ⟨L3, L4⟩ := zwline2 w z q r p
      (by rw [show det3 w z q = -det3 z w q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 3 (by decide) (by decide) (by decide)))
      (by rw [show det3 w z r = -det3 z w r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 4 (by decide) (by decide) (by decide)))
      (by simpa using hD 1 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 4 (by decide) (by decide) (by decide))
      (by rw [show det3 w z p = -det3 z w p by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 1 2 (by decide) (by decide) (by decide)))
      (by rw [show det3 w q p = -det3 w p q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 1 2 3 (by decide) (by decide) (by decide)))
      (by rw [show det3 z q p = -det3 z p q by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 2 3 (by decide) (by decide) (by decide)))
      (by rw [show det3 w r p = -det3 w p r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 1 2 4 (by decide) (by decide) (by decide)))
      (by rw [show det3 z r p = -det3 z p r by unfold det3; ring]; exact neg_ne_zero.mpr (by simpa using hD 0 2 4 (by decide) (by decide) (by decide)))
      (by rw [show det3 q r p = det3 p q r by unfold det3; ring]; simpa using hD 2 3 4 (by decide) (by decide) (by decide))
      (by
        have e : det3 q r p = det3 p q r := by unfold det3; ring
        linarith only [e, hconv.1]) hw.2.1 hw.1 (by
        have e : det3 r p w = -det3 p r w := by unfold det3; ring
        linarith only [e, s3])
      hz.2.1 hz.1 (by
        have e : det3 r p z = -det3 p r z := by unfold det3; ring
        linarith only [e, s1])
    obtain ⟨σ, hσ, hconv⟩ := conv5_342n (P := ![w, z, q, r, s, p, a, b, c]) {
      hD := hDwzqrsp
      h012 := by
        show det3 w z q < 0
        exact L1
      h013 := by
        show det3 w z r < 0
        exact L3
      h023 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h123 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h014 := by
        show 0 < det3 w z s
        exact L2
      h024 := by
        show 0 < det3 w q s
        exact (by
          have e : det3 w q s = det3 q s w := by unfold det3; ring
          linarith only [e, s4])
      h124 := by
        show det3 z q s < 0
        exact (by
          have e : det3 z q s = det3 q s z := by unfold det3; ring
          linarith only [e, s2])
      h034 := by
        show 0 < det3 w r s
        exact (by
          have e : det3 w r s = det3 r s w := by unfold det3; ring
          linarith only [e, hw.2.2.1])
      h134 := by
        show 0 < det3 z r s
        exact (by
          have e : det3 z r s = det3 r s z := by unfold det3; ring
          linarith only [e, hz.2.2.1])
      h234 := by
        show 0 < det3 q r s
        exact hconv.2.2.2
      h015 := by
        show 0 < det3 w z p
        exact L4
      h025 := by
        show det3 w q p < 0
        exact (by
          have e : det3 w q p = -det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h125 := by
        show det3 z q p < 0
        exact (by
          have e : det3 z q p = -det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h035 := by
        show 0 < det3 w r p
        exact (by
          have e : det3 w r p = -det3 p r w := by unfold det3; ring
          linarith only [e, s3])
      h135 := by
        show det3 z r p < 0
        exact (by
          have e : det3 z r p = -det3 p r z := by unfold det3; ring
          linarith only [e, s1])
      h235 := by
        show 0 < det3 q r p
        exact (by
          have e : det3 q r p = det3 p q r := by unfold det3; ring
          linarith only [e, hconv.1])
      h045 := by
        show 0 < det3 w s p
        exact (by
          have e : det3 w s p = det3 s p w := by unfold det3; ring
          linarith only [e, hw.2.2.2])
      h145 := by
        show 0 < det3 z s p
        exact (by
          have e : det3 z s p = det3 s p z := by unfold det3; ring
          linarith only [e, hz.2.2.2])
      h245 := by
        show 0 < det3 q s p
        exact (by
          have e : det3 q s p = det3 p q s := by unfold det3; ring
          linarith only [e, hconv.2.1])
      h345 := by
        show 0 < det3 r s p
        exact (by
          have e : det3 r s p = det3 p r s := by unfold det3; ring
          linarith only [e, hconv.2.2.1])
      h67_0 := by
        show 0 < det3 a b w
        exact hwa.1
      h67_1 := by
        show 0 < det3 a b z
        exact hza.1
      h67_2 := by
        show 0 < det3 a b q
        exact hqa.1
      h67_3 := by
        show 0 < det3 a b r
        exact hra.1
      h67_4 := by
        show 0 < det3 a b s
        exact hsa.1
      h67_5 := by
        show 0 < det3 a b p
        exact hpa.1
      h86_0 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h86_1 := by
        show 0 < det3 c a z
        exact hza.2.2
      h86_2 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h86_3 := by
        show 0 < det3 c a r
        exact hra.2.2
      h86_4 := by
        show 0 < det3 c a s
        exact hsa.2.2
      h86_5 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h78_0 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h78_1 := by
        show 0 < det3 b c z
        exact hza.2.1
      h78_2 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h78_3 := by
        show 0 < det3 b c r
        exact hra.2.1
      h78_4 := by
        show 0 < det3 b c s
        exact hsa.2.1
      h78_5 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h678 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 9, ![w, z, q, r, s, p, a, b, c] i ∈ ({a, b, c, p, q, r, s, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwqrs : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 3, 4, 5, 6, 7, 8] = ![z, w, q, r, s, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwqrs := hD_perm98 hD ![0, 1, 3, 4, 5, 6, 7, 8] (by decide)
    rw [ezwqrs] at hDzwqrs
    have H := conv5_332 a b c q r s z w hDzwqrs habc hqa hra hsa hza hwa
      hconv.2.2.2
      ⟨hz.2.1, hz.2.2.1, (by
          have e : det3 s q z = -det3 q s z := by unfold det3; ring
          linarith only [e, s2])⟩
      ⟨hw.2.1, hw.2.2.1, (by
          have e : det3 s q w = -det3 q s w := by unfold det3; ring
          linarith only [e, s4])⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwrsp : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 4, 5, 2, 6, 7, 8] = ![z, w, r, s, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwrsp := hD_perm98 hD ![0, 1, 4, 5, 2, 6, 7, 8] (by decide)
    rw [ezwrsp] at hDzwrsp
    have H := conv5_332 a b c r s p z w hDzwrsp habc hra hsa hpa hza hwa
      (by
        have e : det3 r s p = det3 p r s := by unfold det3; ring
        linarith only [e, hconv.2.2.1])
      ⟨hz.2.2.1, hz.2.2.2, s1⟩
      ⟨hw.2.2.1, hw.2.2.2, s3⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwpqrs : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 2, 3, 4, 5, 6, 7, 8] = ![z, w, p, q, r, s, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwpqrs := hD_perm9 hD ![0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide)
    rw [ezwpqrs] at hDzwpqrs
    obtain ⟨L1, L2⟩ := zwline1 z w p q r
      (by simpa using hD 0 1 2 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 3 (by decide) (by decide) (by decide))
      (by simpa using hD 1 2 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 4 (by decide) (by decide) (by decide))
      (by simpa using hD 1 2 4 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 4 (by decide) (by decide) (by decide))
      (by simpa using hD 2 3 4 (by decide) (by decide) (by decide))
      hconv.1 hz.1 hz.2.1 s1
      hw.1 hw.2.1 s3
    obtain ⟨L3, L4⟩ := zwline2 z w p q s
      (by simpa using hD 0 1 2 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 3 (by decide) (by decide) (by decide))
      (by simpa using hD 1 2 3 (by decide) (by decide) (by decide))
      (by simpa using hD 0 1 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 2 5 (by decide) (by decide) (by decide))
      (by simpa using hD 1 2 5 (by decide) (by decide) (by decide))
      (by simpa using hD 0 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 1 3 5 (by decide) (by decide) (by decide))
      (by simpa using hD 2 3 5 (by decide) (by decide) (by decide))
      hconv.2.1 hz.1 hz.2.2.2 s2
      hw.1 hw.2.2.2 s4
    obtain ⟨σ, hσ, hconv⟩ := conv5_342n (P := ![z, w, p, q, r, s, a, b, c]) {
      hD := hDzwpqrs
      h012 := by
        show det3 z w p < 0
        exact L1
      h013 := by
        show det3 z w q < 0
        exact L3
      h023 := by
        show 0 < det3 z p q
        exact (by
          have e : det3 z p q = det3 p q z := by unfold det3; ring
          linarith only [e, hz.1])
      h123 := by
        show 0 < det3 w p q
        exact (by
          have e : det3 w p q = det3 p q w := by unfold det3; ring
          linarith only [e, hw.1])
      h014 := by
        show 0 < det3 z w r
        exact L2
      h024 := by
        show 0 < det3 z p r
        exact (by
          have e : det3 z p r = det3 p r z := by unfold det3; ring
          linarith only [e, s1])
      h124 := by
        show det3 w p r < 0
        exact (by
          have e : det3 w p r = det3 p r w := by unfold det3; ring
          linarith only [e, s3])
      h034 := by
        show 0 < det3 z q r
        exact (by
          have e : det3 z q r = det3 q r z := by unfold det3; ring
          linarith only [e, hz.2.1])
      h134 := by
        show 0 < det3 w q r
        exact (by
          have e : det3 w q r = det3 q r w := by unfold det3; ring
          linarith only [e, hw.2.1])
      h234 := by
        show 0 < det3 p q r
        exact hconv.1
      h015 := by
        show 0 < det3 z w s
        exact L4
      h025 := by
        show det3 z p s < 0
        exact (by
          have e : det3 z p s = -det3 s p z := by unfold det3; ring
          linarith only [e, hz.2.2.2])
      h125 := by
        show det3 w p s < 0
        exact (by
          have e : det3 w p s = -det3 s p w := by unfold det3; ring
          linarith only [e, hw.2.2.2])
      h035 := by
        show 0 < det3 z q s
        exact (by
          have e : det3 z q s = det3 q s z := by unfold det3; ring
          linarith only [e, s2])
      h135 := by
        show det3 w q s < 0
        exact (by
          have e : det3 w q s = det3 q s w := by unfold det3; ring
          linarith only [e, s4])
      h235 := by
        show 0 < det3 p q s
        exact hconv.2.1
      h045 := by
        show 0 < det3 z r s
        exact (by
          have e : det3 z r s = det3 r s z := by unfold det3; ring
          linarith only [e, hz.2.2.1])
      h145 := by
        show 0 < det3 w r s
        exact (by
          have e : det3 w r s = det3 r s w := by unfold det3; ring
          linarith only [e, hw.2.2.1])
      h245 := by
        show 0 < det3 p r s
        exact hconv.2.2.1
      h345 := by
        show 0 < det3 q r s
        exact hconv.2.2.2
      h67_0 := by
        show 0 < det3 a b z
        exact hza.1
      h67_1 := by
        show 0 < det3 a b w
        exact hwa.1
      h67_2 := by
        show 0 < det3 a b p
        exact hpa.1
      h67_3 := by
        show 0 < det3 a b q
        exact hqa.1
      h67_4 := by
        show 0 < det3 a b r
        exact hra.1
      h67_5 := by
        show 0 < det3 a b s
        exact hsa.1
      h86_0 := by
        show 0 < det3 c a z
        exact hza.2.2
      h86_1 := by
        show 0 < det3 c a w
        exact hwa.2.2
      h86_2 := by
        show 0 < det3 c a p
        exact hpa.2.2
      h86_3 := by
        show 0 < det3 c a q
        exact hqa.2.2
      h86_4 := by
        show 0 < det3 c a r
        exact hra.2.2
      h86_5 := by
        show 0 < det3 c a s
        exact hsa.2.2
      h78_0 := by
        show 0 < det3 b c z
        exact hza.2.1
      h78_1 := by
        show 0 < det3 b c w
        exact hwa.2.1
      h78_2 := by
        show 0 < det3 b c p
        exact hpa.2.1
      h78_3 := by
        show 0 < det3 b c q
        exact hqa.2.1
      h78_4 := by
        show 0 < det3 b c r
        exact hra.2.1
      h78_5 := by
        show 0 < det3 b c s
        exact hsa.2.1
      h678 := by
        show 0 < det3 a b c
        exact habc }
    have hm : ∀ i : Fin 9, ![z, w, p, q, r, s, a, b, c] i ∈ ({a, b, c, p, q, r, s, z, w} : Finset ℝ²) := by
      intro i; fin_cases i <;> simp
    exact ⟨_, hm (σ 0), _, hm (σ 1), _, hm (σ 2), _, hm (σ 3), _, hm (σ 4), hconv⟩
  · have ezwspq : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 5, 2, 3, 6, 7, 8] = ![z, w, s, p, q, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwspq := hD_perm98 hD ![0, 1, 5, 2, 3, 6, 7, 8] (by decide)
    rw [ezwspq] at hDzwspq
    have H := conv5_332 a b c s p q z w hDzwspq habc hsa hpa hqa hza hwa
      (by
        have e : det3 s p q = det3 p q s := by unfold det3; ring
        linarith only [e, hconv.2.1])
      ⟨hz.2.2.2, hz.1, s2⟩
      ⟨hw.2.2.2, hw.1, s4⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwrsp : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 4, 5, 2, 6, 7, 8] = ![z, w, r, s, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwrsp := hD_perm98 hD ![0, 1, 4, 5, 2, 6, 7, 8] (by decide)
    rw [ezwrsp] at hDzwrsp
    have H := conv5_332 a b c r s p z w hDzwrsp habc hra hsa hpa hza hwa
      (by
        have e : det3 r s p = det3 p r s := by unfold det3; ring
        linarith only [e, hconv.2.2.1])
      ⟨hz.2.2.1, hz.2.2.2, s1⟩
      ⟨hw.2.2.1, hw.2.2.2, s3⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have ezwrsp : ![z, w, p, q, r, s, a, b, c] ∘ ![0, 1, 4, 5, 2, 6, 7, 8] = ![z, w, r, s, p, a, b, c] := by
      funext i; fin_cases i <;> rfl
    have hDzwrsp := hD_perm98 hD ![0, 1, 4, 5, 2, 6, 7, 8] (by decide)
    rw [ezwrsp] at hDzwrsp
    have H := conv5_332 a b c r s p z w hDzwrsp habc hra hsa hpa hza hwa
      (by
        have e : det3 r s p = det3 p r s := by unfold det3; ring
        linarith only [e, hconv.2.2.1])
      ⟨hz.2.2.1, hz.2.2.2, s1⟩
      ⟨hw.2.2.1, hw.2.2.2, s3⟩
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The `(4,4,≥1)` case reduces to `(4,3,≥1)`: `z` lies in `p q r` or in `p r s`. -/
theorem conv5_44 (a b c d p q r s z : ℝ²)
    (hD : ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k →
      det3 (![a, b, c, d, p, q, r, s, z] i) (![a, b, c, d, p, q, r, s, z] j)
        (![a, b, c, d, p, q, r, s, z] k) ≠ 0)
    (hq : Conv4 a b c d) (hp4 : Inside4 a b c d p) (hq4 : Inside4 a b c d q) (hr4 : Inside4 a b c d r)
    (hs4 : Inside4 a b c d s) (hz4 : Inside4 a b c d z)
    (hconv : Conv4 p q r s) (hz : Inside4 p q r s z) :
    HasConv5 ({a, b, c, d, p, q, r, s, z} : Finset ℝ²) := by
  have n : det3 p r z ≠ 0 := by simpa using hD 4 6 8 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne n with s1 | s1
  · have e : ![a, b, c, d, p, q, r, s, z] ∘ ![0, 1, 2, 3, 4, 5, 6, 8] = ![a, b, c, d, p, q, r, z] := by
      funext i; fin_cases i <;> rfl
    have hD' := hD_perm98 hD ![0, 1, 2, 3, 4, 5, 6, 8] (by decide)
    rw [e] at hD'
    have H := conv5_431 a b c d p q r z hD' hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
      hp4.1 hq4.1 hr4.1 hz4.1 hp4.2.1 hq4.2.1 hr4.2.1 hz4.2.1 hp4.2.2.1 hq4.2.2.1 hr4.2.2.1 hz4.2.2.1
      hp4.2.2.2 hq4.2.2.2 hr4.2.2.2 hz4.2.2.2 hconv.1 hz.1 hz.2.1
      (by rw [show det3 r p z = -det3 p r z by unfold det3; ring]; linarith only [s1])
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have e : ![a, b, c, d, p, q, r, s, z] ∘ ![0, 1, 2, 3, 4, 6, 7, 8] = ![a, b, c, d, p, r, s, z] := by
      funext i; fin_cases i <;> rfl
    have hD' := hD_perm98 hD ![0, 1, 2, 3, 4, 6, 7, 8] (by decide)
    rw [e] at hD'
    have H := conv5_431 a b c d p r s z hD' hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
      hp4.1 hr4.1 hs4.1 hz4.1 hp4.2.1 hr4.2.1 hs4.2.1 hz4.2.1 hp4.2.2.1 hr4.2.2.1 hs4.2.2.1 hz4.2.2.1
      hp4.2.2.2 hr4.2.2.2 hs4.2.2.2 hz4.2.2.2 hconv.2.2.1 s1 hz.2.2.1 hz.2.2.2
    refine H.mono ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- General position for eight points of a set in general position. -/
lemma hD8_of_genPos (P : Fin 8 → ℝ²) {T : Finset ℝ²} (hGP : GenPos T) (hmem : ∀ i, P i ∈ T)
    (hinj : Function.Injective P) :
    ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0 :=
  fun i j k hij hjk hik =>
    hGP _ (hmem i) _ (hmem j) _ (hmem k) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)

lemma hD9_of_genPos (P : Fin 9 → ℝ²) {T : Finset ℝ²} (hGP : GenPos T) (hmem : ∀ i, P i ∈ T)
    (hinj : Function.Injective P) :
    ∀ i j k : Fin 9, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0 :=
  fun i j k hij hjk hik =>
    hGP _ (hmem i) _ (hmem j) _ (hmem k) (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik)

lemma genPos_of_nt {P : Finset ℝ²} (hnt : NonTrilinear (P : Set ℝ²)) : GenPos P :=
  fun x hx y hy z hz hxy hyz hxz =>
    det3_ne_zero_of_nt hnt (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz)
      hxy hyz hxz

/-- Ten points in general position contain a convex pentagon. -/
theorem conv5_of_ten' (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²)) :
    HasConv5 P := by
  have hGP : GenPos P := genPos_of_nt hnt
  rcases hull_trichotomy P hGP (by omega) with h5 | ⟨a, b, c, hT⟩ | ⟨a, b, c, d, hQ⟩
  · exact h5
  · -- hull triangle
    obtain ⟨ha, hb, hc, habc, hin⟩ := hT
    have hab : a ≠ b := ne12_of_det3 habc.ne'
    have hac : a ≠ c := ne13_of_det3 habc.ne'
    have hbc : b ≠ c := ne23_of_det3 habc.ne'
    set S1 := ((P.erase a).erase b).erase c with hS1
    have hS1sub : S1 ⊆ P := fun x hx => by
      simp only [S1, Finset.mem_erase] at hx; exact hx.2.2.2
    have hS1card : S1.card = 7 := by
      simp only [S1]
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem ha, h10]
      · exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      · exact Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
    have memS1 : ∀ x, x ∈ S1 → x ≠ c ∧ x ≠ b ∧ x ≠ a ∧ x ∈ P := fun x hx => by
      simpa [S1, Finset.mem_erase, and_assoc] using hx
    rcases hull_trichotomy S1 (hGP.mono hS1sub) (by omega) with h5 | ⟨p, q, r, hT2⟩ |
      ⟨p, q, r, s, hQ2⟩
    · exact h5.mono hS1sub
    · -- second layer a triangle: (3,3,≥2)
      obtain ⟨hp, hq, hr, hpqr, hin2⟩ := hT2
      obtain ⟨hpc, hpb, hpa, hpP⟩ := memS1 p hp
      obtain ⟨hqc, hqb, hqa, hqP⟩ := memS1 q hq
      obtain ⟨hrc, hrb, hra, hrP⟩ := memS1 r hr
      have hpq : p ≠ q := ne12_of_det3 hpqr.ne'
      have hpr : p ≠ r := ne13_of_det3 hpqr.ne'
      have hqr : q ≠ r := ne23_of_det3 hpqr.ne'
      set S2 := ((S1.erase p).erase q).erase r with hS2
      have hS2card : S2.card = 4 := by
        simp only [S2]
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hp, hS1card]
        · exact Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
        · exact Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
      obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
      have memS2 : ∀ x, x ∈ S2 → x ≠ r ∧ x ≠ q ∧ x ≠ p ∧ x ∈ S1 := fun x hx => by
        simpa [S2, Finset.mem_erase, and_assoc] using hx
      obtain ⟨hzr, hzq, hzp, hzS1⟩ := memS2 z hz
      obtain ⟨hwr, hwq, hwp, hwS1⟩ := memS2 w hw
      obtain ⟨hzc, hzb, hza, hzP⟩ := memS1 z hzS1
      obtain ⟨hwc, hwb, hwa, hwP⟩ := memS1 w hwS1
      have hinj : Function.Injective ![z, w, p, q, r, a, b, c] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
          first | exact absurd h ‹_› | exact absurd h.symm ‹_›
      have hmem : ∀ i, ![z, w, p, q, r, a, b, c] i ∈ P := by
        intro i; fin_cases i <;> simp [hzP, hwP, hpP, hqP, hrP, ha, hb, hc]
      have H := conv5_332 a b c p q r z w (hD8_of_genPos _ hGP hmem hinj) habc
        (hin p hpP hpa hpb hpc) (hin q hqP hqa hqb hqc) (hin r hrP hra hrb hrc)
        (hin z hzP hza hzb hzc) (hin w hwP hwa hwb hwc) hpqr
        (hin2 z hzS1 hzp hzq hzr) (hin2 w hwS1 hwp hwq hwr)
      refine H.mono ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · -- second layer a quadrilateral: (3,4,≥2)
      obtain ⟨hp, hq, hr, hs, hconv, hin2⟩ := hQ2
      obtain ⟨hpc, hpb, hpa, hpP⟩ := memS1 p hp
      obtain ⟨hqc, hqb, hqa, hqP⟩ := memS1 q hq
      obtain ⟨hrc, hrb, hra, hrP⟩ := memS1 r hr
      obtain ⟨hsc, hsb, hsa, hsP⟩ := memS1 s hs
      have hpq : p ≠ q := ne12_of_det3 hconv.1.ne'
      have hpr : p ≠ r := ne13_of_det3 hconv.1.ne'
      have hqr : q ≠ r := ne23_of_det3 hconv.1.ne'
      have hps : p ≠ s := ne13_of_det3 hconv.2.1.ne'
      have hqs : q ≠ s := ne23_of_det3 hconv.2.1.ne'
      have hrs : r ≠ s := ne23_of_det3 hconv.2.2.1.ne'
      set S2 := (((S1.erase p).erase q).erase r).erase s with hS2
      have hS2card : S2.card = 3 := by
        simp only [S2]
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
          Finset.card_erase_of_mem hp, hS1card]
        · exact Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
        · exact Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
        · exact Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_erase.mpr ⟨hqs.symm,
            Finset.mem_erase.mpr ⟨hps.symm, hs⟩⟩⟩
      obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
      have memS2 : ∀ x, x ∈ S2 → x ≠ s ∧ x ≠ r ∧ x ≠ q ∧ x ≠ p ∧ x ∈ S1 := fun x hx => by
        simpa [S2, Finset.mem_erase, and_assoc] using hx
      obtain ⟨hzs, hzr, hzq, hzp, hzS1⟩ := memS2 z hz
      obtain ⟨hws, hwr, hwq, hwp, hwS1⟩ := memS2 w hw
      obtain ⟨hzc, hzb, hza, hzP⟩ := memS1 z hzS1
      obtain ⟨hwc, hwb, hwa, hwP⟩ := memS1 w hwS1
      have hinj : Function.Injective ![z, w, p, q, r, s, a, b, c] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
          first | exact absurd h ‹_› | exact absurd h.symm ‹_›
      have hmem : ∀ i, ![z, w, p, q, r, s, a, b, c] i ∈ P := by
        intro i; fin_cases i <;> simp [hzP, hwP, hpP, hqP, hrP, hsP, ha, hb, hc]
      have H := conv5_342 a b c p q r s z w (hD9_of_genPos _ hGP hmem hinj) habc
        (hin p hpP hpa hpb hpc) (hin q hqP hqa hqb hqc) (hin r hrP hra hrb hrc)
        (hin s hsP hsa hsb hsc) (hin z hzP hza hzb hzc) (hin w hwP hwa hwb hwc) hconv
        (hin2 z hzS1 hzp hzq hzr hzs) (hin2 w hwS1 hwp hwq hwr hws)
      refine H.mono ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- hull quadrilateral
    obtain ⟨ha, hb, hc, hd, hq, hin⟩ := hQ
    have hab : a ≠ b := ne12_of_det3 hq.1.ne'
    have hac : a ≠ c := ne13_of_det3 hq.1.ne'
    have hbc : b ≠ c := ne23_of_det3 hq.1.ne'
    have had : a ≠ d := ne13_of_det3 hq.2.1.ne'
    have hbd : b ≠ d := ne23_of_det3 hq.2.1.ne'
    have hcd : c ≠ d := ne23_of_det3 hq.2.2.1.ne'
    set S1 := (((P.erase a).erase b).erase c).erase d with hS1
    have hS1sub : S1 ⊆ P := fun x hx => by
      simp only [S1, Finset.mem_erase] at hx; exact hx.2.2.2.2
    have hS1card : S1.card = 6 := by
      simp only [S1]
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem ha, h10]
      · exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      · exact Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
      · exact Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm,
          Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩⟩
    have memS1 : ∀ x, x ∈ S1 → x ≠ d ∧ x ≠ c ∧ x ≠ b ∧ x ≠ a ∧ x ∈ P := fun x hx => by
      simpa [S1, Finset.mem_erase, and_assoc] using hx
    rcases hull_trichotomy S1 (hGP.mono hS1sub) (by omega) with h5 | ⟨p, q, r, hT2⟩ |
      ⟨p, q, r, s, hQ2⟩
    · exact h5.mono hS1sub
    · -- (4,3,≥1)
      obtain ⟨hp, hq', hr, hpqr, hin2⟩ := hT2
      obtain ⟨hpd, hpc, hpb, hpa, hpP⟩ := memS1 p hp
      obtain ⟨hqd, hqc, hqb, hqa, hqP⟩ := memS1 q hq'
      obtain ⟨hrd, hrc, hrb, hra, hrP⟩ := memS1 r hr
      have hpq : p ≠ q := ne12_of_det3 hpqr.ne'
      have hpr : p ≠ r := ne13_of_det3 hpqr.ne'
      have hqr : q ≠ r := ne23_of_det3 hpqr.ne'
      set S2 := ((S1.erase p).erase q).erase r with hS2
      have hS2card : S2.card = 3 := by
        simp only [S2]
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem hp, hS1card]
        · exact Finset.mem_erase.mpr ⟨hpq.symm, hq'⟩
        · exact Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
      have memS2 : ∀ x, x ∈ S2 → x ≠ r ∧ x ≠ q ∧ x ≠ p ∧ x ∈ S1 := fun x hx => by
        simpa [S2, Finset.mem_erase, and_assoc] using hx
      obtain ⟨hzr, hzq, hzp, hzS1⟩ := memS2 z hz
      obtain ⟨hzd, hzc, hzb, hza, hzP⟩ := memS1 z hzS1
      have hinj : Function.Injective ![a, b, c, d, p, q, r, z] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
          first | exact absurd h ‹_› | exact absurd h.symm ‹_›
      have hmem : ∀ i, ![a, b, c, d, p, q, r, z] i ∈ P := by
        intro i; fin_cases i <;> simp [hzP, hpP, hqP, hrP, ha, hb, hc, hd]
      have ip := hin p hpP hpa hpb hpc hpd
      have iq := hin q hqP hqa hqb hqc hqd
      have ir := hin r hrP hra hrb hrc hrd
      have iz := hin z hzP hza hzb hzc hzd
      have H := conv5_431 a b c d p q r z (hD8_of_genPos _ hGP hmem hinj) hq.1 hq.2.1 hq.2.2.1
        hq.2.2.2 ip.1 iq.1 ir.1 iz.1 ip.2.1 iq.2.1 ir.2.1 iz.2.1 ip.2.2.1 iq.2.2.1 ir.2.2.1 iz.2.2.1
        ip.2.2.2 iq.2.2.2 ir.2.2.2 iz.2.2.2 hpqr (hin2 z hzS1 hzp hzq hzr).1
        (hin2 z hzS1 hzp hzq hzr).2.1 (hin2 z hzS1 hzp hzq hzr).2.2
      refine H.mono ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · -- (4,4,≥1)
      obtain ⟨hp, hq', hr, hs, hconv, hin2⟩ := hQ2
      obtain ⟨hpd, hpc, hpb, hpa, hpP⟩ := memS1 p hp
      obtain ⟨hqd, hqc, hqb, hqa, hqP⟩ := memS1 q hq'
      obtain ⟨hrd, hrc, hrb, hra, hrP⟩ := memS1 r hr
      obtain ⟨hsd, hsc, hsb, hsa, hsP⟩ := memS1 s hs
      have hpq : p ≠ q := ne12_of_det3 hconv.1.ne'
      have hpr : p ≠ r := ne13_of_det3 hconv.1.ne'
      have hqr : q ≠ r := ne23_of_det3 hconv.1.ne'
      have hps : p ≠ s := ne13_of_det3 hconv.2.1.ne'
      have hqs : q ≠ s := ne23_of_det3 hconv.2.1.ne'
      have hrs : r ≠ s := ne23_of_det3 hconv.2.2.1.ne'
      set S2 := (((S1.erase p).erase q).erase r).erase s with hS2
      have hS2card : S2.card = 2 := by
        simp only [S2]
        rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
          Finset.card_erase_of_mem hp, hS1card]
        · exact Finset.mem_erase.mpr ⟨hpq.symm, hq'⟩
        · exact Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
        · exact Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_erase.mpr ⟨hqs.symm,
            Finset.mem_erase.mpr ⟨hps.symm, hs⟩⟩⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
      have memS2 : ∀ x, x ∈ S2 → x ≠ s ∧ x ≠ r ∧ x ≠ q ∧ x ≠ p ∧ x ∈ S1 := fun x hx => by
        simpa [S2, Finset.mem_erase, and_assoc] using hx
      obtain ⟨hzs, hzr, hzq, hzp, hzS1⟩ := memS2 z hz
      obtain ⟨hzd, hzc, hzb, hza, hzP⟩ := memS1 z hzS1
      have hinj : Function.Injective ![a, b, c, d, p, q, r, s, z] := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
          first | exact absurd h ‹_› | exact absurd h.symm ‹_›
      have hmem : ∀ i, ![a, b, c, d, p, q, r, s, z] i ∈ P := by
        intro i; fin_cases i <;> simp [hzP, hpP, hqP, hrP, hsP, ha, hb, hc, hd]
      have H := conv5_44 a b c d p q r s z (hD9_of_genPos _ hGP hmem hinj) hq
        (hin p hpP hpa hpb hpc hpd) (hin q hqP hqa hqb hqc hqd) (hin r hrP hra hrb hrc hrd)
        (hin s hsP hsa hsb hsc hsd) (hin z hzP hza hzb hzc hzd) hconv
        (hin2 z hzS1 hzp hzq hzr hzs)
      refine H.mono ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Ten points in general position contain a convex pentagon (the statement of the blueprint
node `lem:conv5_of_ten`). -/
theorem conv5_of_ten_W3 (P : Finset ℝ²) (h10 : P.card = 10) (hnt : NonTrilinear (P : Set ℝ²)) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, ∃ e ∈ P, Conv5 a b c d e :=
  conv5_of_ten' P h10 hnt

end Erdos216.G5
