module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore
import Mathlib.Order.CompletePartialOrder

namespace CFSG.EvenSporadicStandard.TwoHS
open CFSG
open Subgroup
variable {C : Type*} [Group C] [Finite C]

public theorem pPrimeCore_quotient_bot :
    CFSG.pPrimeCore 2 (C ⧸ CFSG.pPrimeCore 2 C) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [CFSG.pPrimeCore_eq_bot_iff]
  intro K hKn hKc
  set O := CFSG.pPrimeCore 2 C with hO
  set π := QuotientGroup.mk' O with hπ
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective O
  have hn : (K.comap π).Normal := hKn.comap π
  have h3 : (K.comap π).index = K.index := Subgroup.index_comap_of_surjective K hsurj
  have h1 := Subgroup.card_mul_index (K.comap π)
  have h2 := Subgroup.card_mul_index K
  have h4 : Nat.card C = Nat.card (C ⧸ O) * Nat.card O :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup O
  have hi : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hcard : Nat.card (K.comap π) = Nat.card K * Nat.card O := by
    have : Nat.card (K.comap π) * K.index = (Nat.card K * Nat.card O) * K.index := by
      calc Nat.card (K.comap π) * K.index = Nat.card C := by rw [← h3]; exact h1
        _ = Nat.card (C ⧸ O) * Nat.card O := h4
        _ = (Nat.card K * K.index) * Nat.card O := by rw [h2]
        _ = (Nat.card K * Nat.card O) * K.index := by ring
    exact Nat.eq_of_mul_eq_mul_right hi this
  have hcop : Nat.Coprime 2 (Nat.card (K.comap π)) := by
    rw [hcard]
    exact Nat.Coprime.mul_right hKc (CFSG.pPrimeCore_coprime_card (p := 2) (G := C))
  have hle : K.comap π ≤ O := le_sSup ⟨hn, hcop⟩
  rw [eq_bot_iff]
  intro k hk
  obtain ⟨c, rfl⟩ := hsurj k
  have hc : c ∈ O := hle hk
  exact (Subgroup.mem_bot).2 ((QuotientGroup.eq_one_iff c).2 hc)

end CFSG.EvenSporadicStandard.TwoHS

namespace CFSG
open Subgroup
variable {X : Type*} [Group X] [Finite X]

public theorem pPrimeCore_eq_bot_of_normal {p : ℕ} [Fact p.Prime]
    {N : Subgroup X} [N.Normal] (hO : pPrimeCore p X = ⊥) :
    pPrimeCore p ↥N = ⊥ := by
  have hN : ((pPrimeCore p ↥N).map N.subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  have hle : (pPrimeCore p ↥N).map N.subtype ≤ pPrimeCore p X := by
    refine le_sSup ⟨hN, ?_⟩
    rw [Subgroup.card_map_of_injective N.subtype_injective]
    exact pPrimeCore_coprime_card
  rwa [hO, le_bot_iff, Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective] at hle

end CFSG
