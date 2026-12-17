module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Rat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Analysis.Complex.IsIntegral`

Lemmas about notions from `Mathlib.Analysis.Complex.IsIntegral` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_int_of_isIntegral {z : ℂ} (hz : IsIntegral ℤ z) {r : ℚ} (hr : z = r) :
    ∃ n : ℤ, z = n := by
  have hrat : IsIntegral ℤ r := IsIntegral.tower_bot_of_field (B := ℂ) (by
    simpa only [← hr, eq_ratCast] using hz)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  refine ⟨n, ?_⟩
  rw [hr, ← hn]
  simp

section

theorem apply_eq_zero_of_mem_span_int {X : Type*} {S : Set (X → ℂ)} {x : X}
    (h : ∀ s ∈ S, s x = 0) {f : X → ℂ} (hf : f ∈ Submodule.span ℤ S) : f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/--
Isaacs Lemma 3.2 core form: if a complex number is both rational and integral
over `ℤ`, then it is an integer.
-/
theorem isaacs_lemma_3_2_core {z : ℂ}
    (hzint : IsIntegral ℤ z) (hzrat : ∃ q : ℚ, z = (q : ℂ)) :
    ∃ n : ℤ, z = (n : ℂ) := by
  have hrat : z ∈ Set.range (Rat.cast : ℚ → ℂ) := by
    obtain ⟨q, hq⟩ := hzrat
    exact ⟨q, hq.symm⟩
  obtain ⟨n, hn⟩ := (IsIntegral.mem_range_ratCast_iff hzint).mp hrat
  exact ⟨n, hn.symm⟩

/-- `±1` are algebraic integers. -/
lemma pm_one_isIntegral {c : ℂ} (h : c = 1 ∨ c = -1) : IsIntegral ℤ c := by
  rcases h with h1 | hm1
  · rw [h1]
    exact isIntegral_one
  · rw [hm1]
    exact IsIntegral.neg isIntegral_one

theorem step7_natCast_isIntegral (m : ℕ) :
    IsIntegral ℤ (m : ℂ) := by
  exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (m : ℤ)))

end

end CFSG
