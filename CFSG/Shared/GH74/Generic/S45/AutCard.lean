module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.GH74.Generic.S45.AutCard
import Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.LocalAnalysis.AGL81I.Section3.SporBig

public lemma card_dvd_card_centralizer_mul_card_mulAut {X : Type*} [Group X] [Finite X]
    (N : Subgroup X) [hN : N.Normal] :
    Nat.card X ∣ Nat.card (Subgroup.centralizer (N : Set X)) * Nat.card (MulAut N) := by
  have hcard : Nat.card (Subgroup.normalizer (N : Set X)) = Nat.card X := by
    rw [Subgroup.normalizer_eq_top N, Subgroup.card_top]
  rw [← hcard, ← CFSG.GH74.Generic.S45.card_range_normalizerMonoidHom_mul N,
    mul_comm (Nat.card (Subgroup.centralizer (N : Set X)))]
  exact mul_dvd_mul_right (Subgroup.card_subgroup_dvd_card _) _

end CFSG.LocalAnalysis.AGL81I.Section3.SporBig
