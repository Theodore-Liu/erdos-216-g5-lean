/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Layers342o

/-!
# W3: realization of the `(3,4,2)` opposite-sector finite check
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

/-- The normalized opposite-sector configuration: `P 0 … P 5 = z w p q r s`, `P 6 P 7 P 8 = a b c`. -/
structure Cfg342 (P : Fin 9 → ℝ²) : Prop where
  hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0
  h012 : det3 (P 0) (P 1) (P 2) < 0
  h013 : det3 (P 0) (P 1) (P 3) < 0
  h023 : 0 < det3 (P 0) (P 2) (P 3)
  h123 : 0 < det3 (P 1) (P 2) (P 3)
  h014 : 0 < det3 (P 0) (P 1) (P 4)
  h024 : 0 < det3 (P 0) (P 2) (P 4)
  h124 : det3 (P 1) (P 2) (P 4) < 0
  h034 : 0 < det3 (P 0) (P 3) (P 4)
  h134 : 0 < det3 (P 1) (P 3) (P 4)
  h234 : 0 < det3 (P 2) (P 3) (P 4)
  h015 : 0 < det3 (P 0) (P 1) (P 5)
  h025 : det3 (P 0) (P 2) (P 5) < 0
  h125 : det3 (P 1) (P 2) (P 5) < 0
  h035 : 0 < det3 (P 0) (P 3) (P 5)
  h135 : det3 (P 1) (P 3) (P 5) < 0
  h235 : 0 < det3 (P 2) (P 3) (P 5)
  h045 : 0 < det3 (P 0) (P 4) (P 5)
  h145 : 0 < det3 (P 1) (P 4) (P 5)
  h245 : 0 < det3 (P 2) (P 4) (P 5)
  h345 : 0 < det3 (P 3) (P 4) (P 5)
  h67_0 : 0 < det3 (P 6) (P 7) (P 0)
  h67_1 : 0 < det3 (P 6) (P 7) (P 1)
  h67_2 : 0 < det3 (P 6) (P 7) (P 2)
  h67_3 : 0 < det3 (P 6) (P 7) (P 3)
  h67_4 : 0 < det3 (P 6) (P 7) (P 4)
  h67_5 : 0 < det3 (P 6) (P 7) (P 5)
  h86_0 : 0 < det3 (P 8) (P 6) (P 0)
  h86_1 : 0 < det3 (P 8) (P 6) (P 1)
  h86_2 : 0 < det3 (P 8) (P 6) (P 2)
  h86_3 : 0 < det3 (P 8) (P 6) (P 3)
  h86_4 : 0 < det3 (P 8) (P 6) (P 4)
  h86_5 : 0 < det3 (P 8) (P 6) (P 5)
  h78_0 : 0 < det3 (P 7) (P 8) (P 0)
  h78_1 : 0 < det3 (P 7) (P 8) (P 1)
  h78_2 : 0 < det3 (P 7) (P 8) (P 2)
  h78_3 : 0 < det3 (P 7) (P 8) (P 3)
  h78_4 : 0 < det3 (P 7) (P 8) (P 4)
  h78_5 : 0 < det3 (P 7) (P 8) (P 5)
  h678 : 0 < det3 (P 6) (P 7) (P 8)

def rot9 : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 5, 7, 8, 6]

lemma rot9_inj : Function.Injective rot9 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma Cfg342.rot {P : Fin 9 → ℝ²} (c : Cfg342 P) : Cfg342 (P ∘ rot9) where
  hD := fun i j k hij hjk hik => c.hD _ _ _ (rot9_inj.ne hij) (rot9_inj.ne hjk) (rot9_inj.ne hik)
  h012 := c.h012
  h013 := c.h013
  h023 := c.h023
  h123 := c.h123
  h014 := c.h014
  h024 := c.h024
  h124 := c.h124
  h034 := c.h034
  h134 := c.h134
  h234 := c.h234
  h015 := c.h015
  h025 := c.h025
  h125 := c.h125
  h035 := c.h035
  h135 := c.h135
  h235 := c.h235
  h045 := c.h045
  h145 := c.h145
  h245 := c.h245
  h345 := c.h345
  h67_0 := c.h78_0
  h67_1 := c.h78_1
  h67_2 := c.h78_2
  h67_3 := c.h78_3
  h67_4 := c.h78_4
  h67_5 := c.h78_5
  h86_0 := c.h67_0
  h86_1 := c.h67_1
  h86_2 := c.h67_2
  h86_3 := c.h67_3
  h86_4 := c.h67_4
  h86_5 := c.h67_5
  h78_0 := c.h86_0
  h78_1 := c.h86_1
  h78_2 := c.h86_2
  h78_3 := c.h86_3
  h78_4 := c.h86_4
  h78_5 := c.h86_5
  h678 := by show 0 < det3 (P 7) (P 8) (P 6); rw [det3_cyc]; exact c.h678

/-- A hull vertex is not inside the convex quadrilateral `p q r s` (Boolean form; `A B C D` are the
orientations against the four edges `p q`, `q r`, `r s`, `p s`, `E` against the diagonal `p r`). -/
lemma notInsideQuad_bool {A B C D E : ℝ} (hE : E ≠ 0) (hD : D ≠ 0)
    (h1 : ¬ (0 < A ∧ 0 < B ∧ 0 < -E)) (h2 : ¬ (0 < E ∧ 0 < C ∧ 0 < -D)) :
    (!(decide (0 < A) && decide (0 < B) && decide (0 < C) && !decide (0 < D))) = true := by
  by_cases a : 0 < A <;> by_cases b : 0 < B <;> by_cases cc : 0 < C <;> by_cases d : 0 < D <;>
    simp [a, b, cc, d]
  have d' : D < 0 := lt_of_le_of_ne (not_lt.mp d) hD
  rcases lt_or_gt_of_ne hE with e | e
  · exact h1 ⟨a, b, by linarith⟩
  · exact h2 ⟨e, cc, by linarith⟩

theorem cons_lab9 {P : Fin 9 → ℝ²} (c : Cfg342 P) :
    cons1 (lab9 P (P 6)) = true ∧ cons2 (lab9 P (P 6)) = true := by
  refine ⟨?_, ?_⟩
  · unfold cons1
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 1, 2, 3, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 1, 2, 4, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 1, 3, 4, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 2, 3, 4, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![1, 2, 3, 4, 6] (by decide)
  · unfold cons2
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 1, 2, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 1, 3, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 1, 4, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 2, 3, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 2, 4, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![0, 3, 4, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![1, 2, 3, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![1, 2, 4, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![1, 3, 4, 5, 6] (by decide)
    · rw [sub5n_congr idx9_lt7 (asm9_lt35 _ _ _ (lab9 P (P 7)) (lab9 P (P 8))) (by decide) (by decide),
        ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
      exact gp_sub5n P c.hD ![2, 3, 4, 5, 6] (by decide)
    · have h1 := not_inside_of_left c.h86_2 c.h86_3 c.h86_4
      have h2 := not_inside_of_left c.h86_2 c.h86_4 c.h86_5
      rw [det3_swap12 (P 2) (P 4) (P 6)] at h1
      rw [det3_swap12 (P 2) (P 5) (P 6)] at h2
      have := notInsideQuad_bool (c.hD 2 4 6 (by decide) (by decide) (by decide))
        (c.hD 2 5 6 (by decide) (by decide) (by decide)) h1 h2
      simpa [lab9] using this

theorem bothSides_lab9 {P : Fin 9 → ℝ²} (c : Cfg342 P) :
    bothSides15 (lab9 P (P 6)) (lab9 P (P 7)) (lab9 P (P 8)) = true := by
  simp only [bothSides15, List.all_eq_true, List.mem_finRange, true_implies]
  intro t
  fin_cases t <;> simp only [lab9, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
  · exact bothSides_of (c.hD 0 1 6 (by decide) (by decide) (by decide))
      (c.hD 0 1 7 (by decide) (by decide) (by decide))
      (c.hD 0 1 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_0 c.h78_0 c.h86_0) (not_all_right c.h67_0 c.h78_0 c.h86_0)
  · exact bothSides_of (c.hD 0 2 6 (by decide) (by decide) (by decide))
      (c.hD 0 2 7 (by decide) (by decide) (by decide))
      (c.hD 0 2 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_0 c.h78_0 c.h86_0) (not_all_right c.h67_0 c.h78_0 c.h86_0)
  · exact bothSides_of (c.hD 0 3 6 (by decide) (by decide) (by decide))
      (c.hD 0 3 7 (by decide) (by decide) (by decide))
      (c.hD 0 3 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_0 c.h78_0 c.h86_0) (not_all_right c.h67_0 c.h78_0 c.h86_0)
  · exact bothSides_of (c.hD 0 4 6 (by decide) (by decide) (by decide))
      (c.hD 0 4 7 (by decide) (by decide) (by decide))
      (c.hD 0 4 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_0 c.h78_0 c.h86_0) (not_all_right c.h67_0 c.h78_0 c.h86_0)
  · exact bothSides_of (c.hD 1 2 6 (by decide) (by decide) (by decide))
      (c.hD 1 2 7 (by decide) (by decide) (by decide))
      (c.hD 1 2 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_1 c.h78_1 c.h86_1) (not_all_right c.h67_1 c.h78_1 c.h86_1)
  · exact bothSides_of (c.hD 1 3 6 (by decide) (by decide) (by decide))
      (c.hD 1 3 7 (by decide) (by decide) (by decide))
      (c.hD 1 3 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_1 c.h78_1 c.h86_1) (not_all_right c.h67_1 c.h78_1 c.h86_1)
  · exact bothSides_of (c.hD 1 4 6 (by decide) (by decide) (by decide))
      (c.hD 1 4 7 (by decide) (by decide) (by decide))
      (c.hD 1 4 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_1 c.h78_1 c.h86_1) (not_all_right c.h67_1 c.h78_1 c.h86_1)
  · exact bothSides_of (c.hD 2 3 6 (by decide) (by decide) (by decide))
      (c.hD 2 3 7 (by decide) (by decide) (by decide))
      (c.hD 2 3 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_2 c.h78_2 c.h86_2) (not_all_right c.h67_2 c.h78_2 c.h86_2)
  · exact bothSides_of (c.hD 2 4 6 (by decide) (by decide) (by decide))
      (c.hD 2 4 7 (by decide) (by decide) (by decide))
      (c.hD 2 4 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_2 c.h78_2 c.h86_2) (not_all_right c.h67_2 c.h78_2 c.h86_2)
  · exact bothSides_of (c.hD 3 4 6 (by decide) (by decide) (by decide))
      (c.hD 3 4 7 (by decide) (by decide) (by decide))
      (c.hD 3 4 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_3 c.h78_3 c.h86_3) (not_all_right c.h67_3 c.h78_3 c.h86_3)
  · exact bothSides_of (c.hD 0 5 6 (by decide) (by decide) (by decide))
      (c.hD 0 5 7 (by decide) (by decide) (by decide))
      (c.hD 0 5 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_0 c.h78_0 c.h86_0) (not_all_right c.h67_0 c.h78_0 c.h86_0)
  · exact bothSides_of (c.hD 1 5 6 (by decide) (by decide) (by decide))
      (c.hD 1 5 7 (by decide) (by decide) (by decide))
      (c.hD 1 5 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_1 c.h78_1 c.h86_1) (not_all_right c.h67_1 c.h78_1 c.h86_1)
  · exact bothSides_of (c.hD 2 5 6 (by decide) (by decide) (by decide))
      (c.hD 2 5 7 (by decide) (by decide) (by decide))
      (c.hD 2 5 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_2 c.h78_2 c.h86_2) (not_all_right c.h67_2 c.h78_2 c.h86_2)
  · exact bothSides_of (c.hD 3 5 6 (by decide) (by decide) (by decide))
      (c.hD 3 5 7 (by decide) (by decide) (by decide))
      (c.hD 3 5 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_3 c.h78_3 c.h86_3) (not_all_right c.h67_3 c.h78_3 c.h86_3)
  · exact bothSides_of (c.hD 4 5 6 (by decide) (by decide) (by decide))
      (c.hD 4 5 7 (by decide) (by decide) (by decide))
      (c.hD 4 5 8 (by decide) (by decide) (by decide))
      (not_all_left c.h67_4 c.h78_4 c.h86_4) (not_all_right c.h67_4 c.h78_4 c.h86_4)

/-- The two-outer-point Grassmann–Plücker table holds for the real labels of `P 6, P 7`. -/
theorem gp2_lab9 {P : Fin 9 → ℝ²} (c : Cfg342 P) (i j : Fin 68)
    (hi : L342 (B342 i) = lab9 P (P 6)) (hj : L342 (B342 j) = lab9 P (P 7)) : gp2tab i j = true := by
  by_contra hne
  have hf := gp2_spec i j (Bool.eq_false_iff.mpr hne)
  obtain ⟨hinj, hrange⟩ := subs3_ok (gp2wit i j)
  rw [hi, hj, sub5n_congr idx9_lt8 (asm9_lt56 _ _ _ (lab9 P (P 8))) hrange hinj,
    ← signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678] at hf
  exact absurd (gp_sub5n P c.hD _ hinj) (by rw [hf]; decide)

theorem realize342 {P : Fin 9 → ℝ²} (c : Cfg342 P) (i : Fin 108) (hi : L342 i = lab9 P (P 6))
    (h : goodS342 i = true) :
    ∃ σ : Fin 5 → Fin 9, Function.Injective σ ∧
      Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  obtain ⟨hp, hr⟩ := specS342 i h
  refine ⟨sigS342 i, conv5_of_pentOK9 P c.hD _ ?_⟩
  rw [signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
  refine pentOK9_of_congr idx9_lt7 ?_ hr hp
  rw [hi]
  exact asm9_lt35 _ _ _ _ _

theorem realizeP342 {P : Fin 9 → ℝ²} (c : Cfg342 P) (i j : Fin 68)
    (hi : L342 (B342 i) = lab9 P (P 6)) (hj : L342 (B342 j) = lab9 P (P 7))
    (h : goodP342 i j = true) :
    ∃ σ : Fin 5 → Fin 9, Function.Injective σ ∧
      Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  obtain ⟨hp, hr⟩ := specP342 i j h
  refine ⟨sigP342 i j, conv5_of_pentOK9 P c.hD _ ?_⟩
  rw [signs9_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h015 c.h025 c.h125 c.h035 c.h135 c.h235 c.h045 c.h145 c.h245 c.h345 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h67_5 c.h86_0 c.h86_1 c.h86_2 c.h86_3 c.h86_4 c.h86_5 c.h78_0 c.h78_1 c.h78_2 c.h78_3 c.h78_4 c.h78_5 c.h678]
  refine pentOK9_of_congr idx9_lt8 ?_ hr hp
  rw [hi, hj]
  exact asm9_lt56 _ _ _ _

/-- The normalized opposite-sector `(3,4,2)` lemma. -/
theorem conv5_342n {P : Fin 9 → ℝ²} (c : Cfg342 P) :
    ∃ σ : Fin 5 → Fin 9, Function.Injective σ ∧
      Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  have c1 := c.rot
  have c2 := c.rot.rot
  obtain ⟨ia, hia⟩ := labOK342 _ (cons_lab9 c).1 (cons_lab9 c).2
  obtain ⟨ib, hib⟩ := labOK342 _ (cons_lab9 c1).1 (cons_lab9 c1).2
  obtain ⟨ic, hic⟩ := labOK342 _ (cons_lab9 c2).1 (cons_lab9 c2).2
  have hlb : lab9 (P ∘ rot9) ((P ∘ rot9) 6) = lab9 P (P 7) := rfl
  have hlc : lab9 ((P ∘ rot9) ∘ rot9) (((P ∘ rot9) ∘ rot9) 6) = lab9 P (P 8) := rfl
  rw [hlb] at hib
  rw [hlc] at hic
  cases ga : goodS342 ia with
  | true => exact realize342 c ia hia ga
  | false =>
  cases gb : goodS342 ib with
  | true =>
    obtain ⟨σ, hσ, hconv⟩ := realize342 c1 ib hib gb
    exact ⟨rot9 ∘ σ, rot9_inj.comp hσ, hconv⟩
  | false =>
  cases gc : goodS342 ic with
  | true =>
    obtain ⟨σ, hσ, hconv⟩ := realize342 c2 ic hic gc
    exact ⟨rot9 ∘ rot9 ∘ σ, rot9_inj.comp (rot9_inj.comp hσ), hconv⟩
  | false =>
  obtain ⟨i', hi'⟩ := badOK342 ia ga
  obtain ⟨j', hj'⟩ := badOK342 ib gb
  obtain ⟨k', hk'⟩ := badOK342 ic gc
  have ha' : L342 (B342 i') = lab9 P (P 6) := by rw [hi', hia]
  have hb' : L342 (B342 j') = lab9 P (P 7) := by rw [hj', hib]
  have hc' : L342 (B342 k') = lab9 P (P 8) := by rw [hk', hic]
  have g1 := gp2_lab9 c i' j' ha' hb'
  have g2 := gp2_lab9 c1 j' k' hb' hc'
  have g3 := gp2_lab9 c2 k' i' hc' ha'
  cases g12 : goodP342 i' j' with
  | true => exact realizeP342 c i' j' ha' hb' g12
  | false =>
  cases g23 : goodP342 j' k' with
  | true =>
    obtain ⟨σ, hσ, hconv⟩ := realizeP342 c1 j' k' hb' hc' g23
    exact ⟨rot9 ∘ σ, rot9_inj.comp hσ, hconv⟩
  | false =>
  cases g31 : goodP342 k' i' with
  | true =>
    obtain ⟨σ, hσ, hconv⟩ := realizeP342 c2 k' i' hc' ha' g31
    exact ⟨rot9 ∘ rot9 ∘ σ, rot9_inj.comp (rot9_inj.comp hσ), hconv⟩
  | false =>
  have hbs := cover342 i' j' k' (by simp [badpair, g12, g1]) (by simp [badpair, g23, g2])
    (by simp [badpair, g31, g3])
  rw [ha', hb', hc', bothSides_lab9 c] at hbs
  exact absurd hbs (by decide)

end Erdos216.G5
