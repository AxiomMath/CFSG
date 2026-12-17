module

public import CFSG.LocalAnalysis.ComponentInitial.EscapingBlockQuotient
public import CFSG.LocalAnalysis.ComponentInitial.SolvableCoreComponents

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem escaping_block_quotient_non_characteristic_two_centralizer {J : Subgroup G}
    (hq : CFSG.Assembly.IsQuasisimple J) (heven : Even (Nat.card J))
    (hJ : IsUniversalComponent J) (hΔ : (block J).Nontrivial) {L : Subgroup G}
    (hL : CFSG.Assembly.IsQuasisimple L) (hML : blockGroup J ≤ L)
    (hLH : ¬ L ≤ normalizer (blockGroup J : Set G)) :
    ∃ t : L ⧸ center L, orderOf t = 2 ∧
      ¬ CFSG.IsCharacteristicP 2 (centralizer ({t} : Set (L ⧸ center L))) := by
  obtain ⟨-, -, -, -, u, hu, Q, hQ⟩ :=
    escaping_block_quotient_inherits_local_components hq heven hJ hΔ hL hML hLH
  exact ⟨u, hu, fun hchar => not_isComponent_of_isCharacteristicP_two hchar
    (Q.subgroupOf (centralizer ({u} : Set (L ⧸ center L))))
    ((isComponentOf_iff_isComponent_subgroupOf hQ.1).1 hQ)⟩

end CFSG.LocalAnalysis.ComponentInitial
