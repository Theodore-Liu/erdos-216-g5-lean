/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean.SignVectors8

/-!
# W3: the five-point oracle with explicit points

`gp5_explicit` is `gp_signs5` with the sign vector written out for five named points, so that
finite checks (`decide +kernel`) over the ten sorted orientations apply directly.
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.G5

theorem gp5_explicit (p0 p1 p2 p3 p4 : ℝ²)
    (n012 : det3 p0 p1 p2 ≠ 0) (n013 : det3 p0 p1 p3 ≠ 0) (n023 : det3 p0 p2 p3 ≠ 0)
    (n123 : det3 p1 p2 p3 ≠ 0) (n014 : det3 p0 p1 p4 ≠ 0) (n024 : det3 p0 p2 p4 ≠ 0)
    (n124 : det3 p1 p2 p4 ≠ 0) (n034 : det3 p0 p3 p4 ≠ 0) (n134 : det3 p1 p3 p4 ≠ 0)
    (n234 : det3 p2 p3 p4 ≠ 0) :
    GPb ![decide (0 < det3 p0 p1 p2), decide (0 < det3 p0 p1 p3), decide (0 < det3 p0 p2 p3),
      decide (0 < det3 p1 p2 p3), decide (0 < det3 p0 p1 p4), decide (0 < det3 p0 p2 p4),
      decide (0 < det3 p1 p2 p4), decide (0 < det3 p0 p3 p4), decide (0 < det3 p1 p3 p4),
      decide (0 < det3 p2 p3 p4)] = true := by
  have hD : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
      det3 (![p0, p1, p2, p3, p4] i) (![p0, p1, p2, p3, p4] j) (![p0, p1, p2, p3, p4] k) ≠ 0 := by
    intro i j k hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik <;> simp <;>
      first
      | assumption
      | (rw [det3_swap12]; exact neg_ne_zero.mpr ‹_›)
      | (rw [det3_swap23]; exact neg_ne_zero.mpr ‹_›)
      | (rw [det3_cyc]; assumption)
      | (rw [det3_cyc']; assumption)
      | (rw [det3_cyc, det3_swap23]; exact neg_ne_zero.mpr ‹_›)
  have := gp_signs5 ![p0, p1, p2, p3, p4] hD
  convert this using 2
  funext t
  fin_cases t <;> simp [signs5, bvOf] <;> rfl

end Erdos216.G5
