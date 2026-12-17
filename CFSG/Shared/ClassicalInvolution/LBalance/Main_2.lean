module

public import CFSG.Foundations.Basic
import CFSG.ClassicalInvolution.LBalance.Main

namespace CFSG.ComponentClassification.CatLeaf
open CFSG
open Subgroup
open scoped commutatorElement
variable {M : Type} [Group M] [Finite M]

public theorem _root_.CFSG.ComponentClassification.FooteLit.le_pLayer_of_isPComponent_centralizer_singleton {a : M} (ha : orderOf a = 2) {J : Subgroup M}
    (hJa : J ≤ centralizer ({a} : Set M))
    (hJ : IsPComponent 2 (J.subgroupOf (centralizer ({a} : Set M)))) : J ≤ pLayer M 2 := by
  have h1 : J.subgroupOf (centralizer ({a} : Set M)) ≤
      pLayer ↥(centralizer ({a} : Set M)) 2 := le_sSup hJ
  have h2 := map_mono (f := (centralizer ({a} : Set M)).subtype) h1
  rw [map_subgroupOf_eq_of_le hJa] at h2
  have hza : IsPGroup 2 (zpowers a) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ha, pow_one])
  have h3 := ClassicalInvolution.l2PrimeBalance M (zpowers a) hza
  rw [UnbalancedLayer.centralizer_zpowers_eq] at h3
  exact h2.trans h3

end CFSG.ComponentClassification.CatLeaf
