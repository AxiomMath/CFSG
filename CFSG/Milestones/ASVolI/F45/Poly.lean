module

public import CFSG.Milestones.ASVolI.F4Conjugacy
import all CFSG.Milestones.ASVolI.F4

public section

namespace CFSG.ASVolI

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.RankTwoAmalgam CFSG.ASVolI.ChF

section Two

theorem burnsideF45_clause1_two : burnsideF4f_PolygonTwo := by
  refine burnsideF4f_polygonTwo_of_kinds fun κ => ?_
  cases κ
  · exact burnsideF4g_polygon_L3
  · exact burnsideF4g_PolygonKind_Sp4
  · exact burnsideF4g_PolygonKind_G2
  · exact burnsideF4g_PolygonKind_D4tw
  · exact burnsideF4g_PolygonKind_F4tw
  · exact burnsideF4g_PolygonKind_U4
  · exact burnsideF4g_PolygonKind_U5
  · exact burnsideF4g_PolygonKind_G2d
  · exact burnsideF4g_PolygonKind_Tits

end Two

section G2

open CFSG.GH74.BNPair CFSG.Quasithin.H13.F431.BN

end G2

end CFSG.ASVolI
