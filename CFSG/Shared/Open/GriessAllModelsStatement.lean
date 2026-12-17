module

public import CFSG.Foundations.Basic
public import CFSG.Open.GriessAllModelsStatement
import CFSG.RankThree.PerfectCover.HopfCentralCoversSetup
import CFSG.RankThree.PerfectCover.HopfFormula

namespace CFSG.Quasithin.RonanF918
open CFSG.Open
open CFSG.Blueprint.Multiplier

public theorem card_center_dvd_table_of_model (hGA : CFSG.Open.GriessAllModelsStatement)
    {L : Type} [Group L] [Finite L] (hL : CFSG.IsQuasisimple L) {t : StatedLieTag} {n p f : ℕ}
    (hmod : StatedClassicalModel (L ⧸ Subgroup.center L) t n p f) :
    Nat.card (Subgroup.center L) ∣
      ((genericOrders t n p f).1 * (genericOrders t n p f).2) *
        ((exceptionalOrders t n p f).1 * (exceptionalOrders t n p f).2) := by
  have : Group.IsPerfect L := hL.1
  have hm : CFSG.Models.LieModel (L ⧸ Subgroup.center L) t n p f := ⟨hmod.1, .inl hmod⟩
  obtain ⟨-, ⟨e⟩⟩ := hGA _ t n p f hm
  let q := CFSG.RankThree.PerfectCover.centralQuotientMap (MulEquiv.refl (L ⧸ Subgroup.center L))
  have hq : Function.Surjective q :=
    CFSG.RankThree.PerfectCover.centralQuotientMap_surjective _
  have hk : q.ker = Subgroup.center L := CFSG.RankThree.PerfectCover.centralQuotientMap_ker _
  have hXp : Group.IsPerfect (L ⧸ Subgroup.center L) :=
    CFSG.RankThree.PerfectCover.isPerfect_of_quasisimple_quotient hL (MulEquiv.refl _)
  have hψ := CFSG.RankThree.PerfectCover.hopfMultiplierToKer_surjective q hq hk.le
  have h1 : Nat.card q.ker ∣ Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier (L ⧸ Subgroup.center L)) :=
    Subgroup.card_dvd_of_surjective hψ
  rw [hk, Nat.card_congr (CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess _).symm.toEquiv,
    Nat.card_congr e.toEquiv] at h1
  simpa only [generic, exceptional, Nat.card_prod,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod _) ≃ _), Nat.card_zmod] using h1

end CFSG.Quasithin.RonanF918
