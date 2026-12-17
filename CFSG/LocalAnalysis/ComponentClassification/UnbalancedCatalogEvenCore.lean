module

public import CFSG.Foundations.Basic

public section

namespace CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog

variable {G : Type*} [Group G]

theorem odd_card_oddCore [Finite G] : Odd (Nat.card (CFSG.oddCore G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [CFSG.oddCore_eq_piCore, ← CFSG.pPrimeCore_eq_piCore]
  exact Nat.coprime_two_left.mp CFSG.pPrimeCore_coprime_card

theorem not_mem_oddCore_of_sq_eq_one [Finite G] {x : G} (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1) :
    x ∉ CFSG.oddCore G :=
  Adapters.not_mem_oddCore_of_orderOf_eq_two (orderOf_eq_prime hx2 hx1)

theorem oddCore_eq_bot_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (hG : CFSG.oddCore G = ⊥) : CFSG.oddCore H = ⊥ := by
  refine sSup_eq_bot.mpr fun N hN => ?_
  have hc : Nat.card (N.comap e.toMonoidHom) = Nat.card N :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  have hle : N.comap e.toMonoidHom ≤ CFSG.oddCore G :=
    le_oddCore_of_normal (hN.1.comap _) (hc ▸ hN.2)
  rw [hG, le_bot_iff] at hle
  rw [← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective N, hle,
    Subgroup.map_bot]

theorem oddCore_eq_bot_of_isSimpleGroup [Finite G] [IsSimpleGroup G] (heven : Even (Nat.card G)) :
    CFSG.oddCore G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.oddCore G) with h | h
  · exact h
  · have hodd := odd_card_oddCore (G := G)
    rw [h, Subgroup.card_top] at hodd
    exact absurd heven (Nat.not_even_iff_odd.mpr hodd)

end CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog

end

namespace CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog

end CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog

namespace CFSG.ComponentClassification.UnbalancedCatalog.OmegaRadical
variable {M : Type*} [Group M]

public theorem le_oddCore_of_normalized [Finite M] {Y S : Subgroup M} (hSY : S ≤ Y)
    (hnorm : ∀ y ∈ Y, ∀ s ∈ S, y * s * y⁻¹ ∈ S) (hodd : Odd (Nat.card S)) :
    S.subgroupOf Y ≤ CFSG.oddCore ↥Y := by
  refine EvenCatalog.le_oddCore_of_normal ⟨fun s hs y => ?_⟩ ?_
  · rw [Subgroup.mem_subgroupOf] at hs ⊢
    exact hnorm y y.2 s hs
  · rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSY).toEquiv]

end CFSG.ComponentClassification.UnbalancedCatalog.OmegaRadical

namespace CFSG.OddStandard.SmallF3.Omega
open CFSG.ComponentClassification.UnbalancedCatalog.EvenCatalog

public theorem map_oddCore_le {G : Type*} [Group G] [Finite G] (φ : G ≃* G) :
    (oddCore G).map φ.toMonoidHom ≤ oddCore G := by
  apply le_oddCore_of_normal (Subgroup.Normal.map (oddCore_normal (G := G)) _ φ.surjective)
  have hc : Nat.card ((oddCore G).map φ.toMonoidHom) = Nat.card (oddCore G) :=
    Nat.card_congr ((oddCore G).equivMapOfInjective _ φ.injective).toEquiv.symm
  rw [hc]
  exact odd_card_oddCore

end CFSG.OddStandard.SmallF3.Omega
