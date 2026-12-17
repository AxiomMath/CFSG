module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightS1TwoCommonBase
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveShort
public import CFSG.LocalAnalysis.UniquenessCase.UC22DataExt
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenThreeS
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven2EighteenCfg2Fix
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem s16e_twoCg_summands (D : Data G) (hx : DataExt D) (h61 : UC6.R6_1 D) (h127 : R127 D)
    (h1214 : F12.R1214 D) {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V)
    (hset : Setting16 D V₀ V L) (hL : barSub V₀ V hV L ≠ ⊥) (hs : s15 D.M V₀ V hV L = 1)
    {P : s16e_two_NatPred (vStar D.M V₀ V hV L)} (hF : s16e_two_Fam D V₀ V L hV P) :
    ∃ J₀ J₁ : Subgroup (vStar D.M V₀ V hV L),
      P (lStar D.M V₀ V hV L) J₀ ⊥ ∧ P (lStar D.M V₀ V hV L) J₁ ⊥ ∧
      J₀ ⊓ J₁ = ⊥ ∧ J₀ ⊔ J₁ = ⊤ := by
  have h1217 : R1217 D := r1217_of_twelve_seventeen D hx h61 h127 h1214
  have hwtop : wStar D.M V₀ V hV L = ⊤ := s15_Three_wStar_eq_top D h1217 hset.hyp151 hV hL hs
  have hsum : SumOfNat P (lStar D.M V₀ V hV L) ⊤ ⊥ 2 := by
    have h := hF.sum
    rwa [hwtop] at h
  exact s16c167_sumOfNat_two hsum

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
