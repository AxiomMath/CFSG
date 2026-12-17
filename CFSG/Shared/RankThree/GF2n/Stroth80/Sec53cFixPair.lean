module

public import CFSG.RankThree.GF2n.Stroth80.Sec3Stmt
public import CFSG.RankThree.GF2n.Stroth80.Sec5Stmt
import CFSG.RankThree.GF2n.Stroth80.Sec53Odd
import CFSG.RankThree.GF2n.Stroth80.Sec53cFixPair

namespace CFSG.RankThree.GF2n.Stroth80

public theorem stroth53aStatement_holds (h34 : Stroth34Statement) (hRoot : Stroth310RootStatement)
    (h51 : Stroth51Statement) : Stroth53aStatement := by
  have hOdd := stroth53Odd_holds h34 hRoot h51
  have hne := vone_ne_of_odd h34 hRoot h51 hOdd
    (fun G _ _ M Q Z B hc n t hs hsp r hr hplane _ =>
      stroth53FixB_holds h34 hRoot h51 G M Q Z B hc n t hs hsp r hr hplane)
    (fun G _ _ M Q Z B hc n t hs hsp r hr hplane _ =>
      stroth53FixC_holds h34 hRoot h51 G M Q Z B hc n t hs hsp r hr hplane)
  exact stroth53a_of_vone_ne h34 hRoot h51 hne hOdd

end CFSG.RankThree.GF2n.Stroth80
