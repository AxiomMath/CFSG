module

public import Mathlib.GroupTheory.Solvable
import CFSG.FeitThompson.Foundations.DerivedSeriesShift
import CFSG.FeitThompson.Foundations.SubgroupDerivedSeriesLe

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

namespace CFSG.FeitThompson

variable {G : Type*} [Group G]

theorem derivedSeries_le_of_derivedSeries_quotient_eq_bot (N : Subgroup G) [N.Normal] {s : ℕ}
    (hs : Subgroup.derivedSeries (G ⧸ N) s = ⊥) : Subgroup.derivedSeries G s ≤ N := by
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff,
    Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) s]
  exact hs

theorem derivedSeries_add_eq_bot (N : Subgroup G) [N.Normal] {r s : ℕ}
    (hr : Subgroup.derivedSeries N r = ⊥) (hs : Subgroup.derivedSeries (G ⧸ N) s = ⊥) :
    Subgroup.derivedSeries G (r + s) = ⊥ := by
  have hle : Subgroup.derivedSeries G s ≤ N :=
    derivedSeries_le_of_derivedSeries_quotient_eq_bot N hs
  have h1 : (Subgroup.derivedSeries (Subgroup.derivedSeries G s) r).map
      (Subgroup.inclusion hle) ≤ Subgroup.derivedSeries N r :=
    Subgroup.map_derivedSeries_le_derivedSeries _ r
  rw [hr] at h1
  have h2 : (Subgroup.derivedSeries (Subgroup.derivedSeries G s) r).map
      (Subgroup.derivedSeries G s).subtype = ⊥ := by
    rw [← Subgroup.subtype_comp_inclusion hle, ← Subgroup.map_map]
    exact le_bot_iff.mp
      (le_trans (Subgroup.map_mono (f := N.subtype) h1) (Subgroup.map_bot N.subtype).le)
  rw [add_comm, ← map_subtype_derivedSeries_derivedSeries G s r]
  exact h2

theorem isSolvable_of_normal_of_quotient (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable G := by
  obtain ⟨r, hr⟩ := Group.IsSolvable.solvable (G := N)
  obtain ⟨s, hs⟩ := Group.IsSolvable.solvable (G := G ⧸ N)
  exact (Group.isSolvable_def G).2 ⟨r + s, derivedSeries_add_eq_bot N hr hs⟩

end CFSG.FeitThompson
