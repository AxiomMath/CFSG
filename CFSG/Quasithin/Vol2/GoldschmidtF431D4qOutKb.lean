module

public import CFSG.Quasithin.Background.TwoReduced
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic_2

public section

namespace CFSG.Quasithin.H13.F431.D4q.Out

open CFSG.Quasithin CFSG.QuasithinUnique

variable {G : Type*} [Group G] {Kb : Subgroup G}

theorem isSylowTwoOf_subgroupOf {S H : Subgroup G} (hS : S ≤ Kb) (hH : H ≤ Kb)
    (h : IsSylowTwoOf S H) : IsSylowTwoOf (S.subgroupOf Kb) (H.subgroupOf Kb) := by
  refine ⟨fun x hx => h.1 hx, ?_, ?_⟩
  · exact h.2.1.of_injective (Subgroup.subgroupOfEquivOfLe hS).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hS).injective
  · have h1 := Subgroup.relIndex_subgroupOf (H := S) (K := H) (L := Kb) hH
    show ¬ 2 ∣ (S.subgroupOf Kb).relIndex (H.subgroupOf Kb)
    rw [h1]
    exact h.2.2

theorem centerOf_subgroupOf {X : Subgroup G} (hX : X ≤ Kb) :
    centerOf (X.subgroupOf Kb) = (centerOf X).subgroupOf Kb := by
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨hx, Subgroup.mem_centralizer_iff.2 fun y hy => ?_⟩
    exact congrArg Subtype.val ((Subgroup.mem_centralizer_iff.1 hc) ⟨y, hX hy⟩ hy)
  · rintro ⟨hx, hc⟩
    exact ⟨hx, Subgroup.mem_centralizer_iff.2 fun y hy =>
      Subtype.ext ((Subgroup.mem_centralizer_iff.1 hc) y.1 hy)⟩

theorem mem_centerOf_inf_commutator_subgroupOf {X : Subgroup G} (hX : X ≤ Kb) (x : Kb) :
    x ∈ centerOf (X.subgroupOf Kb) ⊓ ⁅X.subgroupOf Kb, X.subgroupOf Kb⁆ ↔
      (x : G) ∈ centerOf X ⊓ ⁅X, X⁆ := by
  rw [centerOf_subgroupOf hX, FeitThompson.commutator_subgroupOf_eq hX]
  rfl

end CFSG.Quasithin.H13.F431.D4q.Out
