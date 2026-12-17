module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Supplementary lemmas for `Mathlib.Order.Filter.AtTopBot.Field`

Lemmas about notions from `Mathlib.Order.Filter.AtTopBot.Field` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Module
variable {K : Type} [Field K]

theorem sq_sub_ne_zero {d : K} (hns : ¬ IsSquare d) {α β : K} (h : α ≠ 0 ∨ β ≠ 0) :
    α ^ 2 - β ^ 2 * d ≠ 0 := by
  intro h0
  by_cases hβ : β = 0
  · subst hβ
    have hα : α = 0 := by simpa using h0
    rcases h with h | h
    · exact h hα
    · exact h rfl
  · apply hns
    refine ⟨α / β, ?_⟩
    field_simp
    linear_combination -h0

end

section

variable {F : Type} [Field F]

theorem ne_zero_of_not_isSquare {ν : F} (hν : ¬ IsSquare ν) : ν ≠ 0 :=
  fun h => hν ⟨0, by rw [h, mul_zero]⟩

end

section

theorem isSquare_units_iff {F : Type} [Field F] {u : Fˣ} : IsSquare u ↔ IsSquare (u : F) := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simp⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩

end

end CFSG
