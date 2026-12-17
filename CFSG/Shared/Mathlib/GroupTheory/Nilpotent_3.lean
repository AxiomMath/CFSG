module

public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

namespace CFSG.Sporadic.Recognition.LyonsSims
open Subgroup
variable {G : Type*} [Group G] [Finite G]

public theorem exists_mem_normalizer_of_lt {H P : Subgroup G} (hP : IsPGroup 2 P) (hHP : H ≤ P)
    (hne : H ≠ P) : ∃ x ∈ P, x ∉ H ∧ x ∈ normalizer (H : Set G) := by
  set IP : Subgroup P := H.subgroupOf P with hIP
  have hIPlt : IP < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hne (le_antisymm hHP fun x hx => ?_)
    have : (⟨x, hx⟩ : P) ∈ IP := by rw [htop]; trivial
    exact mem_subgroupOf.mp this
  have : Group.IsNilpotent P := hP.isNilpotent
  have hlt : IP < normalizer (IP : Set P) := Group.normalizerCondition_of_isNilpotent IP hIPlt
  obtain ⟨x, hxN, hxnot⟩ := exists_mem_notMem_of_lt hlt
  refine ⟨x, x.2, fun hx => hxnot (mem_subgroupOf.mpr hx), ?_⟩
  have hxsub : x ∈ (normalizer (H : Set G)).subgroupOf P := by
    rw [subgroupOf_normalizer_eq hHP]
    exact hxN
  exact mem_subgroupOf.mp hxsub

end CFSG.Sporadic.Recognition.LyonsSims

namespace CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape

public theorem exists_mem_normalizer_of_lt {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {E P : Subgroup G} (hP : IsPGroup p P) (hEP : E < P) :
    ∃ x ∈ P, x ∈ Subgroup.normalizer (E : Set G) ∧ x ∉ E := by
  have : Group.IsNilpotent ↥P := IsPGroup.isNilpotent hP
  have hnc : NormalizerCondition ↥P := Group.normalizerCondition_of_isNilpotent
  have hlt : E.subgroupOf P < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    have : P ≤ E := by
      intro x hx
      have : (⟨x, hx⟩ : ↥P) ∈ E.subgroupOf P := by rw [h]; trivial
      exact this
    exact absurd hEP (not_lt_of_ge this)
  have := hnc _ hlt
  obtain ⟨y, hyN, hyH⟩ := Set.exists_of_ssubset this
  refine ⟨(y : G), y.2, ?_, fun h => hyH h⟩
  rw [Subgroup.mem_normalizer_iff]
  intro g
  have hy' : y⁻¹ ∈ Subgroup.normalizer ((E.subgroupOf P : Subgroup ↥P) : Set ↥P) :=
    Subgroup.inv_mem _ hyN
  constructor
  · intro hg
    have hgP : g ∈ P := hEP.le hg
    have := (Subgroup.mem_normalizer_iff.mp hyN ⟨g, hgP⟩).mp hg
    exact this
  · intro hg
    have hgP : (y : G) * g * (y : G)⁻¹ ∈ P := hEP.le hg
    have h2 := (Subgroup.mem_normalizer_iff.mp hy' ⟨(y : G) * g * (y : G)⁻¹, hgP⟩).mp hg
    have : (y⁻¹ : ↥P) * ⟨(y : G) * g * (y : G)⁻¹, hgP⟩ * y⁻¹⁻¹ = ⟨g, by
      have := P.mul_mem (P.mul_mem (P.inv_mem y.2) hgP) y.2
      simpa [mul_assoc] using this⟩ := by
      apply Subtype.ext
      simp [mul_assoc]
    rw [this] at h2
    exact h2

end CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape
