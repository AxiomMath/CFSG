module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Sylow

namespace CFSG
end CFSG
open CFSG

/-!
# Sylow subgroups inside finite cyclic subgroups

This module packages the ambient-subgroup form needed when taking the full
`p`-part of a cyclic torus.
-/

noncomputable section

namespace CFSG.GorensteinWalter

universe u

/-- A finite cyclic subgroup contains an ambient cyclic subgroup whose order
is the full `p`-part of the cyclic subgroup's order. -/
public theorem exists_cyclic_sylow_subgroup_le
    {G : Type u} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (U : Subgroup G) (hU : IsCyclic U) :
    ∃ R : Subgroup G,
      R ≤ U ∧ IsCyclic R ∧
        Nat.card R = p ^ (Nat.card U).factorization p := by
  let : IsCyclic U := hU
  let P : Sylow p U := Classical.choice Sylow.nonempty
  let R : Subgroup G := (P : Subgroup U).map U.subtype
  have hRU : R ≤ U := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact y.2
  have hRcyclic : IsCyclic R := by
    exact Subgroup.isCyclic_of_le hRU
  have hcard_map : Nat.card R = Nat.card P := by
    let e : P ≃* R :=
      (P : Subgroup U).equivMapOfInjective U.subtype U.subtype_injective
    exact Nat.card_congr e.toEquiv.symm
  refine ⟨R, hRU, hRcyclic, ?_⟩
  rw [hcard_map]
  exact Sylow.card_eq_multiplicity P

end CFSG.GorensteinWalter

end

namespace CFSG.StandardType.L613KG
variable {G : Type} [Group G]

public theorem exists_sylow_le_of_not_dvd [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : ¬ p ∣ H.index) : ∃ S : Sylow p G, (S : Subgroup G) ≤ H := by
  obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow p H))
  have hT : IsPGroup p ((T : Subgroup H).map H.subtype) := T.isPGroup.map _
  have hidx : ¬ p ∣ ((T : Subgroup H).map H.subtype).index := by
    rw [Subgroup.index_map_subtype]
    intro h
    rcases (Nat.Prime.dvd_mul Fact.out).mp h with h1 | h1
    · exact T.not_dvd_index h1
    · exact hH h1
  exact ⟨hT.toSylow hidx, by
    rw [IsPGroup.toSylow_coe]
    exact Subgroup.map_subtype_le _⟩

end CFSG.StandardType.L613KG

namespace CFSG.ComponentClassification.GrSLit.GrS4
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem exists_conj_le_sylow [Finite G] {H : Subgroup G} (T : Sylow 2 G)
    (hTH : (T : Subgroup G) ≤ H) {V : Subgroup G} (hVH : V ≤ H) (hVp : IsPGroup 2 V) :
    ∃ h ∈ H, ∀ x ∈ V, h⁻¹ * x * h ∈ (T : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hVp' : IsPGroup 2 (V.subgroupOf H) :=
    hVp.of_equiv (Subgroup.subgroupOfEquivOfLe hVH).symm
  obtain ⟨S, hS⟩ := hVp'.exists_le_sylow
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H (T.subtype hTH) S
  refine ⟨h, h.2, fun x hx => ?_⟩
  have hxS : (⟨x, hVH hx⟩ : H) ∈ (S : Subgroup H) := hS hx
  rw [← hh, Sylow.smul_def, Sylow.pointwise_smul_def,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Sylow.coe_subtype,
    Subgroup.mem_subgroupOf] at hxS
  convert hxS using 1
  simp [MulAut.inv_def, MulAut.conj_symm_apply]

end CFSG.ComponentClassification.GrSLit.GrS4

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614H
open Subgroup
variable {G : Type} [Group G] [Finite G] {S : Subgroup G} {K : Subgroup G}

public theorem exists_conj_le_of_maximal {p : ℕ} [Fact p.Prime] {Y S T₀ : Subgroup G} (hSY : S ≤ Y)
    (hS : IsPGroup p S)
    (hmax : ∀ Q : Subgroup G, Q ≤ Y → IsPGroup p Q → S ≤ Q → Q = S) (hT₀Y : T₀ ≤ Y)
    (hT₀ : IsPGroup p T₀) : ∃ g ∈ Y, ∀ t ∈ T₀, g⁻¹ * t * g ∈ S := by
  let S' : Sylow p Y :=
    { toSubgroup := S.subgroupOf Y
      maximal_isPGroup := ⟨hS.comap_subtype, fun {Q} hQ hSQ => by
        have hle : S ≤ Q.map Y.subtype := fun s hs => ⟨⟨s, hSY hs⟩, hSQ hs, rfl⟩
        have h := hmax (Q.map Y.subtype) (map_subtype_le Q) (hQ.map _) hle
        rw [← h]
        exact (comap_map_eq_self_of_injective Y.subtype_injective Q).symm.le⟩ }
  obtain ⟨P', hP'⟩ := (hT₀.comap_subtype (K := Y)).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Y S' P'
  refine ⟨g, g.2, fun t ht => ?_⟩
  have hmem : (⟨t, hT₀Y ht⟩ : Y) ∈ ((g • S' : Sylow p Y) : Subgroup Y) := by
    rw [hg]
    exact hP' ht
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
  have h2 : (g⁻¹ * ⟨t, hT₀Y ht⟩ * g : Y) ∈ (S' : Subgroup Y) := by
    simpa [MulAut.smul_def, MulAut.conj_apply] using hmem
  have h3 : ((g⁻¹ * ⟨t, hT₀Y ht⟩ * g : Y) : G) ∈ S := h2
  simpa using h3

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614H
