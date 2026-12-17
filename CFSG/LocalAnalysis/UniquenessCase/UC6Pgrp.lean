module

public import CFSG.LocalAnalysis.UniquenessCase.UC6Dict
public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.MaximalPairGeometry
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC6

open Subgroup CFSG.Open

variable {G : Type} [Group G] [Finite G]

theorem isSubnormal_of_isPGroup {p : ℕ} (hp : p.Prime) {S X : Subgroup G} (hS : IsPGroup p S)
    (hXS : X ≤ S) : IsSubnormal X S := by
  induction' hn : Nat.card S - Nat.card X using Nat.strong_induction_on with n ih generalizing X
  by_cases hXeq : X = S
  · subst hXeq
    exact IsSubnormal.refl _
  · have hlt : X < S := lt_of_le_of_ne hXS hXeq
    have hN : X < S ⊓ normalizer (X : Set G) :=
      pgroup_normalizer_strict_growth p hp S X
        hS hlt
    have hXN : X ≤ S ⊓ normalizer (X : Set G) := hN.le
    have hXn : (X.subgroupOf (S ⊓ normalizer (X : Set G))).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hXN).2 inf_le_right
    have hcard : Nat.card X < Nat.card (S ⊓ normalizer (X : Set G) : Subgroup G) :=
      Subgroup.card_lt_of_lt hN
    have hle : Nat.card (S ⊓ normalizer (X : Set G) : Subgroup G) ≤ Nat.card S :=
      Subgroup.card_le_of_le inf_le_left
    exact IsSubnormal.step hXN hXn (ih _ (by omega) inf_le_left rfl)

end CFSG.LocalAnalysis.UniquenessCase.UC6
