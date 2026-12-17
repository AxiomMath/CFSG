module

public import CFSG.Assembly.Defs
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.LocalCriterionDenominatorAction
import CFSG.Mathlib.Algebra.Group.Pointwise.Set.Card

public noncomputable section

namespace CFSG.ProperTwoGeneratedCore.LocalCriterionDenominator

open CFSG.ShultStronglyClosedTI
open CFSG.ProperTwoGeneratedCore.LocalCriterionGeometry
open CFSG.ProperTwoGeneratedCore.LocalCriterionMaximalPrime
open CFSG.ProperTwoGeneratedCore.LocalCriterionInvariantNormalizer
open scoped BigOperators

variable {G : Type*} [Group G]

@[expose, instance_reducible] def productFixedSetAction (H L : Subgroup G) (v : G)
    (hLC : L ≤ Subgroup.centralizer ({v} : Set G)) :
    MulAction L (elementFixedSet H v) :=
  pointInvariantSetInverseRightAction H L (elementFixedSet H v)
    (fun g hg a ha => centralizer_preserves_elementFixedSet H v g (hLC hg) a ha)

theorem denominator_card_dvd_entire_fixedSet [Finite G] (H W : Subgroup G) (v : G)
    (hWC : W ≤ Subgroup.centralizer ({v} : Set G))
    (a b : pointRightCosetSpace H)
    (hdisjoint : Disjoint (elementFixedSet H v) ({a, b} : Set (pointRightCosetSpace H)))
    (hfix : ∀ x ∈ W, x ≠ 1 → elementFixedSet H x = {a, b}) :
    Nat.card W ∣ Nat.card (elementFixedSet H v) := by
  let := productFixedSetAction H W v hWC
  apply free_action_card_dvd
  intro x p hxp
  by_contra hx
  have hxinv : ((x : G)⁻¹) ≠ 1 := by
    intro h
    apply hx
    exact Subtype.ext (inv_eq_one.mp h)
  have hpfix : p.val ∈ elementFixedSet H ((x : G)⁻¹) :=
    congrArg Subtype.val hxp
  rw [hfix _ (W.inv_mem x.property) hxinv] at hpfix
  exact Set.disjoint_left.mp hdisjoint p.property hpfix

end CFSG.ProperTwoGeneratedCore.LocalCriterionDenominator
