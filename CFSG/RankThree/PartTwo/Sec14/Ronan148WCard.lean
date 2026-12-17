module

public import CFSG.RankThree.PartTwo.Sec14.Ronan148JHJRank

public section

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148W

theorem exists_eq_sup_zpowers_of_card_le_nine {X : Type*} [Group X] [Finite X] {F : Subgroup X}
    {x : X} (hxF : x ∈ F) (hx1 : x ≠ 1) (hF3 : ∀ y ∈ F, y ^ 3 = 1)
    (hFc : ∀ y ∈ F, ∀ z ∈ F, y * z = z * y) (hF9 : Nat.card F ≤ 9) :
    ∃ j ∈ F, F = Subgroup.zpowers x ⊔ Subgroup.zpowers j := by
  by_cases h : F ≤ Subgroup.zpowers x
  · refine ⟨x, hxF, ?_⟩
    rw [sup_idem]
    exact le_antisymm h (Subgroup.zpowers_le.mpr hxF)
  · obtain ⟨j, hjF, hjx⟩ := not_le_iff_exists_mem_notMem.mp h
    have hSF : Subgroup.zpowers x ⊔ Subgroup.zpowers j ≤ F :=
      sup_le (Subgroup.zpowers_le.mpr hxF) (Subgroup.zpowers_le.mpr hjF)
    have hS9 : Nat.card ↥(Subgroup.zpowers x ⊔ Subgroup.zpowers j) = 9 :=
      CFSG.RankThree.PartTwo.Sec14.Ronan148J.card_zpowers_sup_zpowers_eq_nine
        (hFc x hxF j hjF) (hF3 x hxF) hx1 (hF3 j hjF) hjx
    have hEq : Subgroup.zpowers x ⊔ Subgroup.zpowers j = F :=
      Subgroup.eq_of_le_of_card_ge hSF (by rw [hS9]; exact hF9)
    exact ⟨j, hjF, hEq.symm⟩

end CFSG.RankThree.PartTwo.Sec14.Ronan148W
