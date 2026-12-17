
module
public import Certificates.Kernel.F4Gamma.Final



public section

namespace CFSG.RankThree.PartTwo.Sec21.FF81.F4

open CFSG CFSG.RankThree.PartTwo.Sec21 CFSG.RankThree.PartTwo.Sec21.FF79
  CFSG.RankThree.PartTwo.Sec21.FF79.L41 CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
open CFSG.SeitzReduction.F4Pilot

section Cert

theorem kf_F4Graph_holds : KF_F4Graph :=
  kf_F4Graph_of_gamma (by intro K _ _ _ hK; exact KC.F4Gamma.gamma_sylow2_kc K hK)

end Cert

end CFSG.RankThree.PartTwo.Sec21.FF81.F4
