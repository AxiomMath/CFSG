module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
public import CFSG.Open.LocalVocabulary

public section

open Subgroup CFSG.Open
open scoped Pointwise

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

section Sylow

end Sylow

section PCore

variable {G : Type*} [Group G]

end PCore

section Product

end Product

section Permutes

variable {G : Type*} [Group G]

theorem s16c7_permutes_of_cover {X T L : Subgroup G} {z : G} (hXL : X ≤ L)
    (hTL : T ≤ normalizer (L : Set G)) (hTz : ∀ t ∈ T, t * z = z * t)
    (hXz : ∀ x ∈ X, x * z = z * x)
    (hcov : ∀ j ∈ L, j * z = z * j → ∃ x ∈ X, ∃ t ∈ T, j = x * t) :
    (X : Set G) * (T : Set G) = (T : Set G) * (X : Set G) := by
  have key : ∀ x ∈ X, ∀ t ∈ T, ∃ x' ∈ X, ∃ t' ∈ T, t * x = x' * t' := by
    intro x hx t ht
    have hL : t * x * t⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.1 (hTL ht) x).1 (hXL hx)
    have e1 : t⁻¹ * z = z * t⁻¹ := hTz t⁻¹ (T.inv_mem ht)
    have e2 : t * z = z * t := hTz t ht
    have e3 : x * z = z * x := hXz x hx
    have hc : (t * x * t⁻¹) * z = z * (t * x * t⁻¹) := by
      calc (t * x * t⁻¹) * z = t * x * (t⁻¹ * z) := by group
        _ = t * x * (z * t⁻¹) := by rw [e1]
        _ = t * (x * z) * t⁻¹ := by group
        _ = t * (z * x) * t⁻¹ := by rw [e3]
        _ = (t * z) * x * t⁻¹ := by group
        _ = (z * t) * x * t⁻¹ := by rw [e2]
        _ = z * (t * x * t⁻¹) := by group
    obtain ⟨x', hx', t', ht', h⟩ := hcov _ hL hc
    refine ⟨x', hx', t' * t, T.mul_mem ht' ht, ?_⟩
    calc t * x = (t * x * t⁻¹) * t := by group
      _ = (x' * t') * t := by rw [h]
      _ = x' * (t' * t) := by group
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, t, ht, rfl⟩
    obtain ⟨x', hx', t', ht', h⟩ := key x⁻¹ (X.inv_mem hx) t⁻¹ (T.inv_mem ht)
    refine ⟨t'⁻¹, T.inv_mem ht', x'⁻¹, X.inv_mem hx', ?_⟩
    calc t'⁻¹ * x'⁻¹ = (x' * t')⁻¹ := by group
      _ = (t⁻¹ * x⁻¹)⁻¹ := by rw [h]
      _ = x * t := by group
  · rintro _ ⟨t, ht, x, hx, rfl⟩
    obtain ⟨x', hx', t', ht', h⟩ := key x hx t ht
    exact ⟨x', hx', t', ht', h.symm⟩

end Permutes

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
