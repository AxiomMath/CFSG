module

public import Mathlib.Algebra.Group.Commute.Units
public import Init.Core
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Units.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Units.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem commute_units_iff {M : Type*} [Monoid M] (a b : Mˣ) :
    Commute a b ↔ Commute (a : M) (b : M) :=
  ⟨Commute.units_val, fun h => Units.ext h.eq⟩

section

lemma comm_of_isUnit {M : Type*} [Monoid M] {g g' : M} (hg : IsUnit g)
    (h : g * g' = 1) : g' * g = 1 := by
  obtain ⟨u, rfl⟩ := hg
  have hg' : g' = ↑(u⁻¹) := by
    rw [← one_mul g', ← Units.inv_mul u, mul_assoc, h, mul_one]
  rw [hg', Units.inv_mul]

end

end CFSG
