module

public import CFSG.RankThree.GF2n.Smith81.Lin31TwoAlg
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Adjugate
import CFSG.Mathlib.Algebra.Module.Basic
import CFSG.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_8

public section

namespace CFSG.RankThree.GF2n.Smith81

open scoped Matrix

section Plane

variable {F : Type} [Field F]

@[expose] def leftPlane (n₀ : Fin 2 → F) : AddSubgroup (Matrix (Fin 2) (Fin 2) F) where
  carrier := {X | ∃ w : Fin 2 → F, X = Matrix.vecMulVec n₀ w}
  add_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w + w', (Matrix.vecMulVec_add n₀ w w').symm⟩
  zero_mem' := ⟨0, (Matrix.vecMulVec_zero n₀).symm⟩
  neg_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨-w, (Matrix.vecMulVec_neg n₀ w).symm⟩

theorem card_leftPlane_le [Finite F] (n₀ : Fin 2 → F) :
    Nat.card (leftPlane n₀) ≤ Nat.card F ^ 2 := by
  have hsurj : Function.Surjective (fun w : Fin 2 → F =>
      (⟨Matrix.vecMulVec n₀ w, w, rfl⟩ : leftPlane n₀)) := by
    rintro ⟨_, w, rfl⟩
    exact ⟨w, rfl⟩
  have h := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin] at h
  exact h

theorem eq_planeAdd_of_isotropic [Finite F] {u₁ u₂ : Fin 2 → F} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (Δ : AddSubgroup (Matrix (Fin 2) (Fin 2) F)) (hdet : ∀ X ∈ Δ, X.det = 0)
    {n₀ : Fin 2 → F} (hn₀ : n₀ ≠ 0) (hb : Matrix.vecMulVec n₀ u₁ ∈ Δ)
    (hint : ∀ X ∈ Δ, X ∈ planeAdd u₂ → X = 0) (hcard : Nat.card F ^ 2 ≤ Nat.card Δ) :
    Δ = planeAdd u₁ := by
  have hdich : ∀ X ∈ Δ, X ∈ planeAdd u₁ ∨ X ∈ leftPlane n₀ := by
    intro X hX
    by_cases hX0 : X = 0
    · left
      rw [hX0]
      exact zero_mem _
    obtain ⟨a, v, ha, hv, rfl⟩ := ClassicalInvolution.RouteD.Exotic.exists_vecMulVec_of_det_eq_zero hX0 (hdet X hX)
    have h := hdet _ (add_mem hX hb)
    rw [det_vecMulVec_add] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · right
      obtain ⟨c, hc⟩ := exists_smul_of_det_eq_zero hn₀ (w := a) (by linear_combination -h1)
      exact ⟨c • v, by rw [hc, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul]⟩
    · left
      obtain ⟨c, hc⟩ := exists_smul_of_det_eq_zero hu₁ (w := v) (by linear_combination -h2)
      exact ⟨c • a, by rw [hc, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec]⟩
  have hcase : Δ ≤ planeAdd u₁ ∨ Δ ≤ leftPlane n₀ := by
    rw [← AddSubgroupClass.subset_union]
    intro X hX
    exact hdich X hX
  rcases hcase with h | h
  · exact AddSubgroup.eq_of_le_of_card_ge h (by rw [card_planeAdd hu₁]; exact hcard)
  · exfalso
    have hΔ : Δ = leftPlane n₀ :=
      AddSubgroup.eq_of_le_of_card_ge h ((card_leftPlane_le n₀).trans hcard)
    have hmem : Matrix.vecMulVec n₀ u₂ ∈ Δ := by
      rw [hΔ]
      exact ⟨u₂, rfl⟩
    exact Matrix.vecMulVec_ne_zero hn₀ hu₂ (hint _ hmem (vecMulVec_mem_planeAdd n₀ u₂))

end Plane

section Matrix

variable {F : Type} [Field F]

end Matrix

end CFSG.RankThree.GF2n.Smith81
