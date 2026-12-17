module

public import CFSG.Goldschmidt.Basic

public section

namespace CFSG.Goldschmidt75

open CFSG.Open CFSG.Goldschmidt Subgroup

variable {G : Type*} [Group G]

theorem odd_card_oddCore [Finite G] : Odd (Nat.card (goldschmidtOddCore G)) := by
  rw [EvenSporadicStandard.HNRecog.Harada.goldschmidtOddCore_eq_pPrimeCore_local]
  have h : Nat.Coprime 2 (Nat.card (CFSG.pPrimeCore 2 G)) := CFSG.pPrimeCore_coprime_card
  exact Nat.coprime_two_left.mp h

theorem le_oddCore {N : Subgroup G} (hN : N.Normal) (hodd : Odd (Nat.card N)) :
    N ≤ goldschmidtOddCore G :=
  le_sSup ⟨hN, hodd⟩

theorem oddCore_quotient_eq_bot [Finite G] :
    goldschmidtOddCore (G ⧸ goldschmidtOddCore G) = ⊥ :=
  goldschmidtOddCore_quotient_eq_bot G

theorem map_oddCore_le [Finite G] {H : Type*} [Group H] (f : G →* H)
    (hf : Function.Surjective f) : (goldschmidtOddCore G).map f ≤ goldschmidtOddCore H := by
  refine le_oddCore ((goldschmidtOddCore_normal G).map f hf) ?_
  exact Odd.of_dvd_nat odd_card_oddCore (Subgroup.card_map_dvd _ _)

theorem oddCoreOf_le_of_normal [Finite G] {N : Subgroup G} [N.Normal] :
    oddCoreOf N ≤ goldschmidtOddCore G := by
  have : (goldschmidtOddCore N).Characteristic := by
    rw [EvenSporadicStandard.HNRecog.Harada.goldschmidtOddCore_eq_pPrimeCore_local]; infer_instance
  refine le_oddCore (ConjAct.normal_of_characteristic_of_normal) ?_
  have e := Nat.card_congr ((goldschmidtOddCore N).equivMapOfInjective _
    N.subtype_injective).toEquiv
  unfold oddCoreOf
  rw [← e]
  exact odd_card_oddCore

theorem oddCore_eq_bot_of_normal [Finite G] {N : Subgroup G} [N.Normal]
    (hO : goldschmidtOddCore G = ⊥) : goldschmidtOddCore N = ⊥ := by
  have h := oddCoreOf_le_of_normal (N := N)
  rw [hO, le_bot_iff] at h
  exact (Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp h

end CFSG.Goldschmidt75
