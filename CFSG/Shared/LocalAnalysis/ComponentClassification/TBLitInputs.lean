module

public import CFSG.LocalAnalysis.ComponentClassification.TBLitInputs
public import CFSG.RankThree.PerfectCover.HopfCover
import CFSG.RankThree.PerfectCover.HopfFormula

namespace CFSG.GH74.Generic
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Multiplier
open CFSG.Assembly.LowTwoRank
open CFSG.RankThree.PerfectCover

open CFSG.ComponentClassification.TBLit in
public theorem card_hopfMultiplier_of_griess (hGA : GriessMultipliersAllModels) {X : Type} [Group X]
    {t : StatedLieTag} {n p f : ℕ} (hm : CFSG.Models.LieModel X t n p f) :
    Nat.card (hopfMultiplier X) =
      (genericOrders t n p f).1 * (genericOrders t n p f).2 *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  obtain ⟨-, ⟨e⟩⟩ := hGA X t n p f hm
  rw [← Nat.card_congr (hopfMultiplierEquivGriess X).toEquiv, Nat.card_congr e.toEquiv,
    Nat.card_prod]
  unfold generic exceptional
  simp only [Nat.card_prod, Nat.card_congr (Multiplicative.toAdd : _ ≃ _), Nat.card_zmod]

end CFSG.GH74.Generic
