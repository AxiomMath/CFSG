module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2K0
public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Case2Cyclic
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor (PointConfig pointConfig_of_u3)

variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x : G}
  {J : Subgroup G}

theorem u3_K0_pComplement_core {Typ : ℕ → ∀ (Q : Type) [Group Q], Prop} (hc : PointConfig Typ G p P M x J)
    (_hP : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G))
    (hDcyc : IsCyclic ↥((P : Subgroup G) ⊓ u3K0 p x J)) (hxD : x ∈ (P : Subgroup G) ⊓ u3K0 p x J)
    (hxo' : orderOf x = p) :
    ∃ N₀ : Subgroup G, N₀ ≤ u3K0 p x J ∧
      (∀ c ∈ Subgroup.centralizer ({x} : Set G), ∀ n ∈ N₀, c * n * c⁻¹ ∈ N₀) ∧
      (∀ n ∈ N₀, Nat.Coprime p (orderOf n)) ∧
      ∀ k ∈ u3K0 p x J, ∃ n ∈ N₀, ∃ d ∈ (P : Subgroup G) ⊓ u3K0 p x J, k = n * d := by
  have hp : p.Prime := hc.prime
  have : Fact p.Prime := ⟨hp⟩
  have hnorm := u3K0_conj_gen hc
  have hK₀C : u3K0 p x J ≤ Subgroup.centralizer ({x} : Set G) := fun k hk => hk.1
  have hK₀N : Subgroup.centralizer ({x} : Set G) ≤ Subgroup.normalizer ((u3K0 p x J : Subgroup G) : Set G) := by
    intro c hcC
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor
    · exact fun hk => hnorm c hcC k hk
    · intro hk
      have := hnorm c⁻¹ ((Subgroup.centralizer ({x} : Set G)).inv_mem hcC) _ hk
      simpa [mul_assoc] using this
  have hsyl : CFSG.ABGLocalTools.IsSylowOf p ((P : Subgroup G) ⊓ Subgroup.centralizer ({x} : Set G))
      (Subgroup.centralizer ({x} : Set G)) := hc.generic.2.2.1
  have hsyl' : CFSG.ABGLocalTools.IsSylowOf p ((P : Subgroup G) ⊓ u3K0 p x J) (u3K0 p x J) := by
    have := hsyl.inf_of_le_normalizer hK₀C hK₀N
    rwa [inf_assoc, inf_eq_right.mpr hK₀C] at this
  obtain ⟨Q, hQ⟩ := hsyl'.exists_sylow_eq_subgroupOf
  have hxK : x ∈ u3K0 p x J := hxD.2
  have hQc : IsCyclic (Q : Subgroup (u3K0 p x J)) := by
    have hcyc := hDcyc
    rw [hQ]
    exact (MulEquiv.isCyclic (Subgroup.subgroupOfEquivOfLe (inf_le_right : (P : Subgroup G) ⊓ u3K0 p x J ≤ u3K0 p x J))).mpr hcyc
  have hxQ : (⟨x, hxK⟩ : u3K0 p x J) ∈ (Q : Subgroup (u3K0 p x J)) := by
    rw [hQ, Subgroup.mem_subgroupOf]
    exact hxD
  have hxo : orderOf (⟨x, hxK⟩ : u3K0 p x J) = p := by
    rw [Subgroup.orderOf_mk]
    exact hxo'
  have hxc : ∀ y : u3K0 p x J, y * ⟨x, hxK⟩ = ⟨x, hxK⟩ * y := by
    intro y
    apply Subtype.ext
    exact (y.2.1 x (Set.mem_singleton x)).symm
  have hQN := GL83P3U3RemarkAux.burnside_normalizer_le_centralizer hp Q hQc hxQ hxo hxc
  obtain ⟨N, hN1, hN2, hN3⟩ := burnside_exists_complement hp Q hQN
  refine ⟨N.map (u3K0 p x J).subtype, Subgroup.map_subtype_le N, ?_, ?_, ?_⟩
  · intro c hcC n hn
    obtain ⟨n', hn', rfl⟩ := hn
    have hmem : c * (n' : G) * c⁻¹ ∈ u3K0 p x J := hnorm c hcC n' n'.2
    have hm : (⟨c * (n' : G) * c⁻¹, hmem⟩ : u3K0 p x J) ∈ N := by
      apply hN2
      rw [Subgroup.orderOf_mk]
      have h1 : orderOf (c * (n' : G) * c⁻¹) = orderOf (n' : G) := by
        have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective (n' : G)
        simpa using this
      rw [h1, Subgroup.orderOf_coe]
      exact hN1 n' hn'
    exact ⟨_, hm, rfl⟩
  · rintro n ⟨n', hn', rfl⟩
    have := hN1 n' hn'
    rwa [← Subgroup.orderOf_coe] at this
  · intro k hk
    obtain ⟨n', hn', d', hd', hkd⟩ := hN3 ⟨k, hk⟩
    rw [hQ, Subgroup.mem_subgroupOf] at hd'
    exact ⟨n', ⟨n', hn', rfl⟩, d', hd', congrArg Subtype.val hkd⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3
