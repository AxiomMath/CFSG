module

public import CFSG.Sporadic.Schreier.RuAutInnerBase
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Sporadic.Schreier.RuAutInner

namespace CFSG.EvenSporadicStandard.RuStd.FactsA
open Subgroup
open CFSG.Sporadic.RuSchreier

public theorem card_centralizer_ruA0' :
    Nat.card (centralizer ({ruA0'} : Set ruP)) = 116480 := by
  rw [card_centralizer_subgroup]
  have h : (ruP ⊓ centralizer ({(ruA0' : Equiv.Perm (Fin 4060))} : Set (Equiv.Perm (Fin 4060))) :
      Subgroup (Equiv.Perm (Fin 4060))) = ruL := ruCentralizer_a
  rw [h, card_ruL]

end CFSG.EvenSporadicStandard.RuStd.FactsA

namespace CFSG.GH74.Generic.S45
open CFSG.Sporadic.RuSchreier

public theorem ru_card_centralizer_involution
    {t : Equiv.Perm (Fin 4060)} (ht : t ∈ ruP) (h2 : orderOf t = 2) :
    Nat.card ↥(ruP ⊓ Subgroup.centralizer ({t} : Set (Equiv.Perm (Fin 4060)))) = 245760 ∨
      Nat.card ↥(ruP ⊓ Subgroup.centralizer ({t} : Set (Equiv.Perm (Fin 4060)))) = 116480 := by
  have hinv : t ∈ {t | t ∈ ruP ∧ orderOf t = 2} := ⟨ht, h2⟩
  rw [ruInvolutions_eq] at hinv
  rcases hinv with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · left
    rw [ru_card_inf_centralizer_conj hg, ← ruC_eq_centralizer, card_ruC]
  · right
    rw [ru_card_inf_centralizer_conj hg, ruCentralizer_a, card_ruL]

end CFSG.GH74.Generic.S45
