module

public import Mathlib.GroupTheory.Perm.Centralizer
import CFSG.Mathlib.GroupTheory.Perm.Cycle.Type

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

theorem gamma_perm_card_centralizer_seven (g : Equiv.Perm (Fin 8)) (hg : orderOf g = 7) :
    Nat.card ↥(Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 8)))) = 7 := by
  have hct : g.cycleType = {7} :=
    cycleType_eq_singleton_of_prime_order g (by decide) (by decide) hg
  rw [Equiv.Perm.nat_card_centralizer g, hct]
  decide

theorem gamma_perm_card_centralizer_five (g : Equiv.Perm (Fin 8)) (hg : orderOf g = 5) :
    Nat.card ↥(Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 8)))) = 30 := by
  have hct : g.cycleType = {5} :=
    cycleType_eq_singleton_of_prime_order g (by decide) (by decide) hg
  rw [Equiv.Perm.nat_card_centralizer g, hct]
  decide

end CFSG.EvenSporadicStandard.HNRecog.Section3
