module

public import CFSG.CharacterTheory.TwoRankLowerBound.CommutingInvolutions
public import CFSG.CharacterTheory.TwoRankLowerBound.RankTransport
import CFSG.Mathlib.GroupTheory.PGroup

public section

open CFSG.Open

namespace CFSG.TwoRankLowerBound.Helpers

theorem exists_unique_involution_of_rank_one_two_group (G : Type*) [Group G] [Finite G]
    [Nontrivial G] (htwogroup : IsPGroup 2 G) (hrank : twoRank G ≤ 1) :
    ∃ involution : G, orderOf involution = 2 ∧
      ∀ other : G, orderOf other = 2 → other = involution := by
  obtain ⟨involution, horder, hcentral⟩ := exists_central_involution_of_two_group G htwogroup
  refine ⟨involution, horder, ?_⟩
  intro other hother
  apply commuting_involutions_eq_of_twoRank_le_one G hrank other involution hother horder
  exact Subgroup.mem_center_iff.mp hcentral other

theorem exists_unique_involution_of_rank_one_sylow (G : Type*) [Group G] [Finite G]
    (heven : Even (Nat.card G)) (hrank : twoRank G ≤ 1) (sylow : Sylow 2 G) :
    ∃ involution : G, involution ∈ sylow ∧ orderOf involution = 2 ∧
      ∀ other : G, other ∈ sylow → orderOf other = 2 → other = involution := by
  have : Nontrivial (sylow : Subgroup G) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr
      (sylow.ne_bot_of_dvd_card (even_iff_two_dvd.mp heven))
  obtain ⟨involution, horder, hunique⟩ :=
    exists_unique_involution_of_rank_one_two_group (sylow : Subgroup G)
      sylow.isPGroup ((twoRank_subgroup_le _).trans hrank)
  refine ⟨involution, involution.property,
    (Subgroup.orderOf_coe involution).trans horder, ?_⟩
  intro other hmember hother
  have hequal := hunique ⟨other, hmember⟩
    ((Subgroup.orderOf_coe ⟨other, hmember⟩).symm.trans hother)
  exact congrArg Subtype.val hequal

end CFSG.TwoRankLowerBound.Helpers

end

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck155R1L2

public theorem res1L2B_isTwoLocal_map_mulEquiv {G H : Type*} [Group G] [Group H] {K : Subgroup G}
    (hK : CFSG.Open.IsTwoLocal K) (e : G ≃* H) : CFSG.Open.IsTwoLocal (K.map e.toMonoidHom) := by
  obtain ⟨P, hP, hP2, rfl⟩ := hK
  refine ⟨P.map e.toMonoidHom, ?_, hP2.map _, Subgroup.map_equiv_normalizer_eq P e⟩
  rwa [Ne, Subgroup.map_eq_bot_iff_of_injective P e.injective]

end CFSG.RankThree.PartTwo.Sec15.Liebeck155R1L2
