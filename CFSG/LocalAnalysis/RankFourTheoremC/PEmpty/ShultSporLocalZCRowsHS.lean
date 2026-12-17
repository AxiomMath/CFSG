module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.ShultSporLocalZC
public import CFSG.Sporadic.Bridge.HSSurj
import Certificates.Kernel.HSZC.Glue

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal

open CFSG.Blueprint

set_option maxHeartbeats 4000000 in
theorem row_HS_7 :
    KFactSporLocalRow .HS 7 := by
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.HS.nonempty_mulEquiv
  exact @row_of_zcw .HS 7 NativeSporadic.HS inferInstance inferInstance ⟨e⟩
    (by rw [CFSG.Sporadic.HS.card_HS]; norm_num) CertificateChecks.HSZCK.zcw_HS_kernel (by decide)

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal
