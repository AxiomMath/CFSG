module

public import CFSG.GH74.GLS.Balance.Bender.Ambient
public import CFSG.LocalAnalysis.SignalizerFunctor.NormalQuotientFrattini
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.GH74.GLS.Balance

open Subgroup CFSG CFSG.GH74.GLS

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem exists_invariant_sylow {K P : Subgroup G} (hP : IsPGroup p ↥P)
    (hn : P ≤ normalizer (K : Set G)) :
    ∃ S : Subgroup G, IsSylowIn p S K ∧ P ≤ normalizer (S : Set G) := by
  set M : Subgroup G := K ⊔ P with hM
  have hKM : K ≤ M := le_sup_left
  have hPM : P ≤ M := le_sup_right
  have hMn : M ≤ normalizer (K : Set G) := sup_le Subgroup.le_normalizer hn
  have hKn : (K.subgroupOf M).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hKM).2 hMn
  have hP' : IsPGroup p ↥(P.subgroupOf M) := hP.comap_of_injective M.subtype M.subtype_injective
  obtain ⟨S', hS'⟩ := hP'.exists_le_sylow
  obtain ⟨R, hR⟩ := CFSG.SignalizerFunctor.Helpers.normal_subgroup_sylow_intersection p
    (Fact.out : p.Prime) (K.subgroupOf M) S'
  refine ⟨(K.subgroupOf M ⊓ (S' : Subgroup ↥M)).map M.subtype, ?_, ?_⟩
  · have h1 := isSylowIn_of_sylow p R
    rw [hR] at h1
    have h2 := IsSylowIn.map M.subtype_injective h1
    rwa [Subgroup.map_subgroupOf_eq_of_le hKM] at h2
  · have key : ∀ g ∈ P, ∀ x ∈ (K.subgroupOf M ⊓ (S' : Subgroup ↥M)).map M.subtype,
        g * x * g⁻¹ ∈ (K.subgroupOf M ⊓ (S' : Subgroup ↥M)).map M.subtype := by
      intro g hg x hx
      obtain ⟨t, ⟨htK, htS⟩, rfl⟩ := hx
      have hgS : (⟨g, hPM hg⟩ : ↥M) ∈ (S' : Subgroup ↥M) := hS' hg
      refine ⟨⟨g, hPM hg⟩ * t * ⟨g, hPM hg⟩⁻¹, ⟨?_, ?_⟩, ?_⟩
      · exact hKn.conj_mem t htK ⟨g, hPM hg⟩
      · exact (S' : Subgroup ↥M).mul_mem ((S' : Subgroup ↥M).mul_mem hgS htS)
          ((S' : Subgroup ↥M).inv_mem hgS)
      · rfl
    intro g hg
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx; exact key g hg x hx
    · intro hx
      have := key g⁻¹ (P.inv_mem hg) _ hx
      simpa [mul_assoc] using this

end CFSG.GH74.GLS.Balance
