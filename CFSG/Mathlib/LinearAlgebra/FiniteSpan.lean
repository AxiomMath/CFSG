module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
public import Init.Core
public import Init.Data.Zero
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.FiniteSpan`

Lemmas about notions from `Mathlib.LinearAlgebra.FiniteSpan` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {K : Type} [Field K]

theorem card_top_vec [Finite K] : Nat.card (⊤ : Submodule K (Fin 3 → K)) = Nat.card K ^ 3 := by
  rw [Nat.card_congr (Submodule.topEquiv (R := K) (M := Fin 3 → K)).toEquiv, Nat.card_fun,
    Nat.card_fin]

end

section

lemma eq_span_singleton_of_ne_zero_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {F : Submodule K V} {x b : V} (hb : b ∈ F) (hb0 : b ≠ 0)
    (hle : F ≤ Submodule.span K {x}) : F = Submodule.span K {x} ∧ Nat.card ↥F = Nat.card K := by
  have hx : x ∈ F := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hb)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hb0 hc.symm
    have hxb : x ∈ Submodule.span K ({b} : Set V) := by
      rw [Submodule.mem_span_singleton]
      exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩
    exact (Submodule.span_le.mpr (by simpa using hb)) hxb
  have hx0 : x ≠ 0 := by
    intro h0
    have : b ∈ Submodule.span K ({x} : Set V) := hle hb
    rw [h0] at this
    exact hb0 (by simpa using this)
  have hF : F = Submodule.span K {x} :=
    le_antisymm hle (Submodule.span_le.mpr (by simpa using hx))
  refine ⟨hF, ?_⟩
  rw [hF]
  have : Module.Finite K ↥(Submodule.span K {x}) := FiniteDimensional.span_singleton K x
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_span_singleton hx0, pow_one]

end

end CFSG
