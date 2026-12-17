module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34Sec5Rank
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.ComponentClassification.GrSLit.GrS5

open CFSG Subgroup CFSG.ComponentClassification.UnbalancedLayer

variable {G : Type} [Group G]

variable [Finite G]

theorem exists_unbalancing_commute_of_sylow {a x t : G} {J S : Subgroup G}
    (hT : GSUnbalancingTriple a x J) (hSyl : IsSylowTwoIn S (normalizer (J : Set G)))
    (hcent : ∀ s ∈ S, s * a = a * s) (ht : orderOf t = 2)
    (hJt : J ≤ centralizer ({t} : Set G)) :
    ∃ a' x' : G, GSUnbalancingTriple a' x' J ∧ a' * t = t * a' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htN : t ∈ normalizer (J : Set G) :=
    sec35_mem_normalizer_of_comm fun j hj => (mem_centralizer_singleton_iff.mp (hJt hj)).symm
  have ht2 : IsPGroup 2 (zpowers t) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ht, pow_one])
  obtain ⟨n, hnN, hn⟩ := exists_conjugate_le_of_isSylowTwoIn hSyl (zpowers_le.mpr htN) ht2
  have htn : n⁻¹ * t * n ∈ S := hn ⟨t, mem_zpowers t, by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]⟩
  have hcomm := hcent _ htn
  have hT' := GSThmB.Eight2.gsUnbalancingTriple_conjugate hT n⁻¹
  rw [inv_inv, conjugate_eq_of_mem_normalizer (inv_mem hnN)] at hT'
  refine ⟨n * a * n⁻¹, n * x * n⁻¹, hT', ?_⟩
  calc n * a * n⁻¹ * t = n * (a * (n⁻¹ * t * n)) * n⁻¹ := by group
    _ = n * ((n⁻¹ * t * n) * a) * n⁻¹ := by rw [hcomm]
    _ = t * (n * a * n⁻¹) := by group

end CFSG.ComponentClassification.GrSLit.GrS5
