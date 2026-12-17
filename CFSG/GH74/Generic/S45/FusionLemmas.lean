module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import Mathlib.GroupTheory.Nilpotent
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.Generic

open CFSG CFSG.ABGLocalTools Subgroup
open scoped Pointwise

theorem exists_mem_normalizer_conj_eq {G : Type*} [Group G] [Finite G] {x : G} {T : Subgroup G}
    (hT : IsSylowOf 2 T (centralizer ({x} : Set G))) (_hx : x ∈ T)
    (hab : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) {g : G} (hg : g * x * g⁻¹ ∈ T) :
    ∃ n ∈ normalizer (T : Set G), n * x * n⁻¹ = g * x * g⁻¹ := by
  have hTy : T ≤ centralizer ({g * x * g⁻¹} : Set G) := fun t ht =>
    mem_centralizer_singleton_iff.mpr (hab t ht _ hg)
  have hC := conjugation_centralizer_singleton_eq x g
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  have hT1 : IsSylowOf 2 (T.map (MulAut.conj g).toMonoidHom)
      (centralizer ({g * x * g⁻¹} : Set G)) := by
    rw [← hC]
    exact isSylowOf_map_conj_aux hT g
  have hT2 : IsSylowOf 2 T (centralizer ({g * x * g⁻¹} : Set G)) := by
    refine isSylowOf_of_card hTy ?_
    rw [hT.card_eq, ← hC, Subgroup.card_map_of_injective hinj]
  obtain ⟨k, hk, hkT⟩ := ABGTheoremB.V56.exists_mem_conj_of_isSylowOf hT1 hT2
  refine ⟨k * g, ?_, ?_⟩
  · rw [mem_set_normalizer_iff'']
    intro z
    have h1 := hkT z
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at h1
    have e : (k * g)⁻¹ * z * (k * g) = g⁻¹ * (k⁻¹ * z * k) * g := by group
    rw [SetLike.mem_coe, SetLike.mem_coe, e]
    exact h1
  · have hky : k * (g * x * g⁻¹) = g * x * g⁻¹ * k := mem_centralizer_singleton_iff.mp hk
    calc k * g * x * (k * g)⁻¹ = k * (g * x * g⁻¹) * k⁻¹ := by group
      _ = g * x * g⁻¹ * k * k⁻¹ := by rw [hky]
      _ = g * x * g⁻¹ := by group

theorem isSylowOf_top_of_isolated {G : Type*} [Group G] [Finite G] {x : G} {T : Subgroup G}
    (hT : IsSylowOf 2 T (centralizer ({x} : Set G))) (hx : x ∈ T)
    (hiso : ∀ g : G, g * x * g⁻¹ ∈ T → g * x * g⁻¹ = x) : IsSylowOf 2 T ⊤ := by
  obtain ⟨S, hTS⟩ := hT.isPGroup.exists_le_sylow
  have hS : IsPGroup 2 (S : Subgroup G) := S.isPGroup
  have hTeq : T = (S : Subgroup G) := by
    by_contra hne
    have hlt : T < (S : Subgroup G) := lt_of_le_of_ne hTS hne
    have : Group.IsNilpotent (S : Subgroup G) := IsPGroup.isNilpotent hS
    have hne' : T.subgroupOf (S : Subgroup G) < ⊤ := by
      rw [lt_top_iff_ne_top, Ne, Subgroup.subgroupOf_eq_top]
      exact not_le_of_gt hlt
    obtain ⟨s, hsN, hsT⟩ :=
      exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent _ hne')
    have hxS : x ∈ (S : Subgroup G) := hTS hx
    have hs1 : (s : G) * x * (s : G)⁻¹ ∈ T :=
      Subgroup.mem_subgroupOf.mp
        ((mem_normalizer_iff.mp hsN ⟨x, hxS⟩).mp (Subgroup.mem_subgroupOf.mpr hx))
    have hsC : (s : G) ∈ centralizer ({x} : Set G) :=
      mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp (hiso _ hs1))
    have hQS : T ⊔ zpowers (s : G) ≤ (S : Subgroup G) := sup_le hTS (zpowers_le.mpr s.2)
    have hQC : T ⊔ zpowers (s : G) ≤ centralizer ({x} : Set G) :=
      sup_le hT.le (zpowers_le.mpr hsC)
    have hQ : T ⊔ zpowers (s : G) = T := hT.eq_of_le le_sup_left hQC (hS.to_le hQS)
    have hsmem : (s : G) ∈ T ⊔ zpowers (s : G) := Subgroup.mem_sup_right (mem_zpowers _)
    rw [hQ] at hsmem
    exact hsT (Subgroup.mem_subgroupOf.mpr hsmem)
  rw [hTeq]
  refine isSylowOf_iff.mpr ⟨le_top, hS, ?_⟩
  rw [Subgroup.relIndex_top_right]
  exact S.not_dvd_index

end CFSG.GH74.Generic
