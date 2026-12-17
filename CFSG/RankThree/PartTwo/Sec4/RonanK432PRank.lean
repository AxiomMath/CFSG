module

public import CFSG.RankThree.PartTwo.Sec4.RonanK432RowTools

public section

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432

theorem listRow_of_card {S : Type} [Group S] [Finite S] (h3 : 3 ∣ Nat.card S)
    (h9 : ¬ 9 ∣ Nat.card S) : ListRow S :=
  listRow_of_pRank_eq_one (LocalAnalysis.UniquenessCase.PartTwo.s15_Three_pRank3_eq_one_of_card h3 h9)

theorem listRow_of_pRank_le_one {S : Type} [Group S] [Finite S]
    (h : CFSG.Open.pRank 3 (⊤ : Subgroup S) ≤ 1) : ListRow S := by
  intro z hz _
  left
  refine le_antisymm h ?_
  refine CFSG.SectionRank.le_pRank (by norm_num) (E := Subgroup.zpowers z) le_top ?_ (k := 1) ?_
  · refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
    · obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp a.2
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp b.2
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        show z ^ 3 = 1 by rw [← hz]; exact pow_orderOf_eq_one z, one_zpow]
  · rw [Nat.card_zpowers, hz, pow_one]

end CFSG.RankThree.PartTwo.Sec4.RonanK432
