module

public import Certificates.Certificate16958
import Certificates.Kernel.KDenseP.M13

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteen

open CFSG.Monster CFSG.Monster.AxisCount CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.AGLEmbedding.Norton.GenD13 CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterEleven

theorem gw_vtW13 : gw vtW13 = gw tW13 * gw vW13 := gw_append _ _

theorem gw_bW13 : gw bW13 = gw genD13W1 ^ 5 * gw genD13W2 ^ 9 * gw genD13W0 := by
  rw [bW13, gw_append, gw_append, AGLEmbedding.Norton.MON11_13.gw_powL, AGLEmbedding.Norton.MON11_13.gw_powL, mul_assoc]

theorem gw_bpW13 : gw bpW13 = gw genD13W1 ^ 10 * gw genD13W2 ^ 5 * gw genD13W0 := by
  rw [bpW13, gw_append, gw_append, AGLEmbedding.Norton.MON11_13.gw_powL, AGLEmbedding.Norton.MON11_13.gw_powL, mul_assoc]

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteen
