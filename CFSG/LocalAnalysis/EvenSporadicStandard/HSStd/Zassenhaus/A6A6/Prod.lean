module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HSStd.Zassenhaus.A6A6.Config
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Alternating_2

public section

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.A6A6

open Subgroup

variable {V : Type} [Group V] {G : Type} [Group G] {ρ : G →* MulAut V}

theorem Config.nonempty_sup_equiv (c : Config ρ) :
    Nonempty (↥(c.C ⊔ c.D) ≃* alternatingGroup (Fin 6) × alternatingGroup (Fin 6)) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_prod c.comm c.inf_CD
  exact ⟨e.trans (MulEquiv.prodCongr c.eC c.eD)⟩

theorem Config.card_sup (c : Config ρ) : Nat.card ↥(c.C ⊔ c.D) = 129600 := by
  rw [card_sup_of_comm c.comm c.inf_CD, Nat.card_congr c.eC.toEquiv, Nat.card_congr c.eD.toEquiv,
    ComponentClassification.CatalogueSchreierAlternating.DegreeSix.card_alternating_six]

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.A6A6
