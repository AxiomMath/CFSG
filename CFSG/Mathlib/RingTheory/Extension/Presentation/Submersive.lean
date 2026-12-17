module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Supplementary lemmas for `Mathlib.RingTheory.Extension.Presentation.Submersive`

Lemmas about notions from `Mathlib.RingTheory.Extension.Presentation.Submersive` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped MatrixGroups in
theorem not_isPGroup_sl2_three : ¬ IsPGroup 2 SL(2, ZMod 3) := by
  intro h
  obtain ⟨g, hg3, hg1⟩ : ∃ g : SL(2, ZMod 3), g ^ 3 = 1 ∧ g ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ho : orderOf g = 3 := orderOf_eq_prime hg3 hg1
  obtain ⟨k, hk⟩ := h g
  have h3 : 3 ∣ 2 ^ k := ho ▸ orderOf_dvd_of_pow_eq_one hk
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by norm_num)

end CFSG
