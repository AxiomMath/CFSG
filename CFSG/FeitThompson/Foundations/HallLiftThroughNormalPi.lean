module

public import CFSG.FeitThompson.Foundations.HallContainsNormalPrimeSupport
import CFSG.FeitThompson.Foundations.QuotientOrderByNormal
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

open Pointwise

namespace CFSG.FeitThompson

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

variable {G G' : Type*} [Group G] [Group G'] {π : Set ℕ} {m n : ℕ}

theorem isHallSubgroup_iff_natCard_div [Finite G] {H : Subgroup G} :
    IsHallSubgroup π H ↔
      IsPiNumber π (Nat.card H) ∧ IsPiNumber πᶜ (Nat.card G / Nat.card H) := by
  rw [isHallSubgroup_iff, Subgroup.index_eq_card, natCard_quotient_eq_natCard_div]

theorem isHallSubgroup_iff_natCard_range_leftCoset {H : Subgroup G} :
    IsHallSubgroup π H ↔ IsPiNumber π (Nat.card H) ∧
      IsPiNumber πᶜ (Nat.card (Set.range fun g : G => g • (H : Set G))) := by
  rw [isHallSubgroup_iff, natCard_range_leftCoset]

theorem IsHallSubgroup.comap_of_surjective [Finite G] {f : G →* G'}
    (hf : Function.Surjective f) (hker : IsPiNumber π (Nat.card f.ker))
    {J : Subgroup G'} (hJ : IsHallSubgroup π J) : IsHallSubgroup π (J.comap f) :=
  ⟨by rw [natCard_comap_of_surjective hf J]; exact hker.mul hJ.1,
    by rw [Subgroup.index_comap_of_surjective J hf]; exact hJ.2⟩

theorem IsHallSubgroup.comap_mk' [Finite G] {N : Subgroup G} [N.Normal]
    (hN : IsPiNumber π (Nat.card N)) {J : Subgroup (G ⧸ N)} (hJ : IsHallSubgroup π J) :
    IsHallSubgroup π (J.comap (QuotientGroup.mk' N)) :=
  hJ.comap_of_surjective (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk'])

theorem le_comap_mk' {N : Subgroup G} [N.Normal] (J : Subgroup (G ⧸ N)) :
    N ≤ J.comap (QuotientGroup.mk' N) :=
  (QuotientGroup.ker_mk' N).ge.trans (Subgroup.ker_le_comap _ J)

end

end CFSG.FeitThompson

