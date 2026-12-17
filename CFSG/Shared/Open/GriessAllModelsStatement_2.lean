module

public import CFSG.Foundations.Basic
public import CFSG.Open.GriessAllModelsStatement
import CFSG.RankThree.PerfectCover.HopfFormula

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open CFSG.Blueprint
open CFSG.Blueprint.Multiplier
open CFSG.Open (StatedLieTag)
open scoped commutatorElement

public theorem l34g_card_center_dvd_table (hGA : CFSG.Open.GriessAllModelsStatement)
    {L : Type} [Group L] [Finite L] (hL : CFSG.IsQuasisimple L) {t : StatedLieTag} {n p f : ℕ}
    (hm : CFSG.Models.LieModel (L ⧸ center L) t n p f) :
    Nat.card (center L) ∣ ((genericOrders t n p f).1 * (genericOrders t n p f).2) *
      ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  obtain ⟨-, ⟨e⟩⟩ := hGA _ t n p f hm
  have hcard : Nat.card (CFSG.Open.griessHopfMultiplier (L ⧸ center L)) =
      ((genericOrders t n p f).1 * (genericOrders t n p f).2) *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
    rw [Nat.card_congr e.toEquiv, GH74.GLS.Stage2.Signalizer.Odd87.card_generic_exceptional']
  have h1 := l34g_card_center_dvd_hopf hL
  rwa [hcard] at h1

end CFSG.OddStandard.SmallF3.Omega
