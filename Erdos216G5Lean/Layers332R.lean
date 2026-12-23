/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.Layers332

/-!
# W3: realization of the `(3,3,2)` finite check
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

/-- The normalized `(3,3,2)` configuration: `P 0 … P 4 = z w p q r`, `P 5 P 6 P 7 = a b c`. -/
structure Cfg332 (P : Fin 8 → ℝ²) : Prop where
  hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (P i) (P j) (P k) ≠ 0
  h012 : 0 < det3 (P 0) (P 1) (P 2)
  h013 : 0 < det3 (P 0) (P 1) (P 3)
  h023 : 0 < det3 (P 0) (P 2) (P 3)
  h123 : 0 < det3 (P 1) (P 2) (P 3)
  h014 : det3 (P 0) (P 1) (P 4) < 0
  h024 : det3 (P 0) (P 2) (P 4) < 0
  h124 : det3 (P 1) (P 2) (P 4) < 0
  h034 : 0 < det3 (P 0) (P 3) (P 4)
  h134 : 0 < det3 (P 1) (P 3) (P 4)
  h234 : 0 < det3 (P 2) (P 3) (P 4)
  h56_0 : 0 < det3 (P 5) (P 6) (P 0)
  h56_1 : 0 < det3 (P 5) (P 6) (P 1)
  h56_2 : 0 < det3 (P 5) (P 6) (P 2)
  h56_3 : 0 < det3 (P 5) (P 6) (P 3)
  h56_4 : 0 < det3 (P 5) (P 6) (P 4)
  h75_0 : 0 < det3 (P 7) (P 5) (P 0)
  h75_1 : 0 < det3 (P 7) (P 5) (P 1)
  h75_2 : 0 < det3 (P 7) (P 5) (P 2)
  h75_3 : 0 < det3 (P 7) (P 5) (P 3)
  h75_4 : 0 < det3 (P 7) (P 5) (P 4)
  h67_0 : 0 < det3 (P 6) (P 7) (P 0)
  h67_1 : 0 < det3 (P 6) (P 7) (P 1)
  h67_2 : 0 < det3 (P 6) (P 7) (P 2)
  h67_3 : 0 < det3 (P 6) (P 7) (P 3)
  h67_4 : 0 < det3 (P 6) (P 7) (P 4)
  h567 : 0 < det3 (P 5) (P 6) (P 7)

/-- Cyclic rotation of the three outer points. -/
def rot8 : Fin 8 → Fin 8 := ![0, 1, 2, 3, 4, 6, 7, 5]

lemma rot8_inj : Function.Injective rot8 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

lemma Cfg332.rot {P : Fin 8 → ℝ²} (c : Cfg332 P) : Cfg332 (P ∘ rot8) where
  hD := fun i j k hij hjk hik => c.hD _ _ _ (rot8_inj.ne hij) (rot8_inj.ne hjk) (rot8_inj.ne hik)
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
  h56_0 := c.h67_0
  h56_1 := c.h67_1
  h56_2 := c.h67_2
  h56_3 := c.h67_3
  h56_4 := c.h67_4
  h75_0 := c.h56_0
  h75_1 := c.h56_1
  h75_2 := c.h56_2
  h75_3 := c.h56_3
  h75_4 := c.h56_4
  h67_0 := c.h75_0
  h67_1 := c.h75_1
  h67_2 := c.h75_2
  h67_3 := c.h75_3
  h67_4 := c.h75_4
  h567 := by show 0 < det3 (P 6) (P 7) (P 5); rw [det3_cyc]; exact c.h567

lemma notInside_bool {A B C : ℝ} (hC : C ≠ 0) (h : ¬ (0 < A ∧ 0 < B ∧ 0 < -C)) :
    (!(decide (0 < A) && decide (0 < B) && !decide (0 < C))) = true := by
  rcases lt_or_gt_of_ne hC with c | c
  · have c' : 0 < -C := by linarith
    by_cases a : 0 < A <;> by_cases b : 0 < B <;> simp_all
  · simp [c]

theorem cons_lab {P : Fin 8 → ℝ²} (c : Cfg332 P) : cons332 (lab P (P 5)) = true := by
  unfold cons332
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [sub5_congr idx8_lt6 (asm_lt20 _ _ _ (lab P (P 6)) (lab P (P 7))) (by decide) (by decide),
      ← signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    exact gp_sub5 P c.hD ![0, 1, 2, 3, 5] (by decide)
  · rw [sub5_congr idx8_lt6 (asm_lt20 _ _ _ (lab P (P 6)) (lab P (P 7))) (by decide) (by decide),
      ← signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    exact gp_sub5 P c.hD ![0, 1, 2, 4, 5] (by decide)
  · rw [sub5_congr idx8_lt6 (asm_lt20 _ _ _ (lab P (P 6)) (lab P (P 7))) (by decide) (by decide),
      ← signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    exact gp_sub5 P c.hD ![0, 1, 3, 4, 5] (by decide)
  · rw [sub5_congr idx8_lt6 (asm_lt20 _ _ _ (lab P (P 6)) (lab P (P 7))) (by decide) (by decide),
      ← signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    exact gp_sub5 P c.hD ![0, 2, 3, 4, 5] (by decide)
  · rw [sub5_congr idx8_lt6 (asm_lt20 _ _ _ (lab P (P 6)) (lab P (P 7))) (by decide) (by decide),
      ← signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    exact gp_sub5 P c.hD ![1, 2, 3, 4, 5] (by decide)
  · have hni := not_inside_of_left c.h75_2 c.h75_3 c.h75_4
    rw [det3_swap12 (P 2) (P 4) (P 5)] at hni
    have := notInside_bool (c.hD 2 4 5 (by decide) (by decide) (by decide)) hni
    simpa [lab] using this

theorem bothSides_lab {P : Fin 8 → ℝ²} (c : Cfg332 P) :
    bothSides (lab P (P 5)) (lab P (P 6)) (lab P (P 7)) = true := by
  simp only [bothSides, List.all_eq_true, List.mem_finRange, true_implies]
  intro t
  fin_cases t <;> simp only [lab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_fin_one]
  · exact bothSides_of (c.hD 0 1 5 (by decide) (by decide) (by decide))
      (c.hD 0 1 6 (by decide) (by decide) (by decide))
      (c.hD 0 1 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_0 c.h67_0 c.h75_0) (not_all_right c.h56_0 c.h67_0 c.h75_0)
  · exact bothSides_of (c.hD 0 2 5 (by decide) (by decide) (by decide))
      (c.hD 0 2 6 (by decide) (by decide) (by decide))
      (c.hD 0 2 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_0 c.h67_0 c.h75_0) (not_all_right c.h56_0 c.h67_0 c.h75_0)
  · exact bothSides_of (c.hD 0 3 5 (by decide) (by decide) (by decide))
      (c.hD 0 3 6 (by decide) (by decide) (by decide))
      (c.hD 0 3 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_0 c.h67_0 c.h75_0) (not_all_right c.h56_0 c.h67_0 c.h75_0)
  · exact bothSides_of (c.hD 0 4 5 (by decide) (by decide) (by decide))
      (c.hD 0 4 6 (by decide) (by decide) (by decide))
      (c.hD 0 4 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_0 c.h67_0 c.h75_0) (not_all_right c.h56_0 c.h67_0 c.h75_0)
  · exact bothSides_of (c.hD 1 2 5 (by decide) (by decide) (by decide))
      (c.hD 1 2 6 (by decide) (by decide) (by decide))
      (c.hD 1 2 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_1 c.h67_1 c.h75_1) (not_all_right c.h56_1 c.h67_1 c.h75_1)
  · exact bothSides_of (c.hD 1 3 5 (by decide) (by decide) (by decide))
      (c.hD 1 3 6 (by decide) (by decide) (by decide))
      (c.hD 1 3 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_1 c.h67_1 c.h75_1) (not_all_right c.h56_1 c.h67_1 c.h75_1)
  · exact bothSides_of (c.hD 1 4 5 (by decide) (by decide) (by decide))
      (c.hD 1 4 6 (by decide) (by decide) (by decide))
      (c.hD 1 4 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_1 c.h67_1 c.h75_1) (not_all_right c.h56_1 c.h67_1 c.h75_1)
  · exact bothSides_of (c.hD 2 3 5 (by decide) (by decide) (by decide))
      (c.hD 2 3 6 (by decide) (by decide) (by decide))
      (c.hD 2 3 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_2 c.h67_2 c.h75_2) (not_all_right c.h56_2 c.h67_2 c.h75_2)
  · exact bothSides_of (c.hD 2 4 5 (by decide) (by decide) (by decide))
      (c.hD 2 4 6 (by decide) (by decide) (by decide))
      (c.hD 2 4 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_2 c.h67_2 c.h75_2) (not_all_right c.h56_2 c.h67_2 c.h75_2)
  · exact bothSides_of (c.hD 3 4 5 (by decide) (by decide) (by decide))
      (c.hD 3 4 6 (by decide) (by decide) (by decide))
      (c.hD 3 4 7 (by decide) (by decide) (by decide))
      (not_all_left c.h56_3 c.h67_3 c.h75_3) (not_all_right c.h56_3 c.h67_3 c.h75_3)

theorem realize332 {P : Fin 8 → ℝ²} (c : Cfg332 P) (i j : Fin 42)
    (hi : L332 i = lab P (P 5)) (hj : L332 j = lab P (P 6))
    (h : goodS332 i = true ∨ goodP332 i j = true) :
    ∃ σ : Fin 5 → Fin 8, Function.Injective σ ∧
      Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  rcases h with h | h
  · obtain ⟨hp, hr⟩ := specS332 i h
    refine ⟨sigS332 i, conv5_of_pentOK P c.hD _ ?_⟩
    rw [signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    refine pentOK_of_congr idx8_lt6 ?_ hr hp
    rw [hi]
    exact asm_lt20 _ _ _ _ _
  · obtain ⟨hp, hr⟩ := specP332 i j h
    refine ⟨sigP332 i j, conv5_of_pentOK P c.hD _ ?_⟩
    rw [signs8_eq P c.h012 c.h013 c.h023 c.h123 c.h014 c.h024 c.h124 c.h034 c.h134 c.h234 c.h56_0 c.h56_1 c.h56_2 c.h56_3 c.h56_4 c.h75_0 c.h75_1 c.h75_2 c.h75_3 c.h75_4 c.h67_0 c.h67_1 c.h67_2 c.h67_3 c.h67_4 c.h567]
    refine pentOK_of_congr idx8_lt7 ?_ hr hp
    rw [hi, hj]
    exact asm_lt35 _ _ _ _

/-- The normalized `(3,3,2)` lemma: a convex pentagon among the eight points. -/
theorem conv5_332n {P : Fin 8 → ℝ²} (c : Cfg332 P) :
    ∃ σ : Fin 5 → Fin 8, Function.Injective σ ∧
      Conv5 (P (σ 0)) (P (σ 1)) (P (σ 2)) (P (σ 3)) (P (σ 4)) := by
  have c1 := c.rot
  have c2 := c.rot.rot
  obtain ⟨ia, hia⟩ := labOK332 _ (cons_lab c)
  obtain ⟨ib, hib⟩ := labOK332 _ (cons_lab c1)
  obtain ⟨ic, hic⟩ := labOK332 _ (cons_lab c2)
  have hlb : lab (P ∘ rot8) ((P ∘ rot8) 5) = lab P (P 6) := rfl
  have hlc : lab ((P ∘ rot8) ∘ rot8) (((P ∘ rot8) ∘ rot8) 5) = lab P (P 7) := rfl
  rw [hlb] at hib
  rw [hlc] at hic
  have hc := cover332 ia ib ic (by rw [hia, hib, hic]; exact bothSides_lab c)
  simp only [Bool.or_eq_true] at hc
  rcases hc with ((((h | h) | h) | h) | h) | h
  · exact realize332 c ia ib hia hib (Or.inl h)
  · exact realize332 c ia ib hia hib (Or.inr h)
  · obtain ⟨σ, hσ, hconv⟩ := realize332 c1 ib ic hib hic (Or.inl h)
    exact ⟨rot8 ∘ σ, rot8_inj.comp hσ, hconv⟩
  · obtain ⟨σ, hσ, hconv⟩ := realize332 c1 ib ic hib hic (Or.inr h)
    exact ⟨rot8 ∘ σ, rot8_inj.comp hσ, hconv⟩
  · obtain ⟨σ, hσ, hconv⟩ := realize332 c2 ic ia hic hia (Or.inl h)
    exact ⟨rot8 ∘ rot8 ∘ σ, rot8_inj.comp (rot8_inj.comp hσ), hconv⟩
  · obtain ⟨σ, hσ, hconv⟩ := realize332 c2 ic ia hic hia (Or.inr h)
    exact ⟨rot8 ∘ rot8 ∘ σ, rot8_inj.comp (rot8_inj.comp hσ), hconv⟩

end Erdos216.G5
