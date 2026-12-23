/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216G5Lean

/-!
# Erdős Problem 216, `g(5) = 10`: proof

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos216

theorem erdos_216.variants.g5 : (cardSet 5).Nonempty ∧ g 5 = 10 :=
  G5C.erdos_216_variants_g5_proof

end Erdos216
