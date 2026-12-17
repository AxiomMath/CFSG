module

public import CFSG.Monster.Existence.InvolutionClasses
import CFSG.Monster.AxisCount.BabySetup
import CFSG.Monster.Tri.GmatF1Type

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
open CFSG.Open
open CFSG.Monster
open CFSG.Monster.Generated
open CFSG.Monster.Existence

public theorem natCard_centralizer_tGmat :
    Nat.card ↥(Subgroup.centralizer ({tGmat} : Set Gmat)) = 2 * monsterBabyOrder := by
  rw [Nat.card_congr CFSG.Monster.Tri.centEquivCgen.toEquiv,
    CFSG.Monster.AxisCount.Baby.natCard_Cgen, CFSG.Monster.AxisCount.natCard_Jstar]
  norm_num [monsterBabyOrder]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
