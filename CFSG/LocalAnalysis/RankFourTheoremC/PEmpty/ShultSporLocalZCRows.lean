module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.ShultSporLocalZC
public import CFSG.Sporadic.Bridge.M22
public import CFSG.Sporadic.Bridge.M23Surj
public import Certificates.Certificate42301
import Certificates.Kernel.MZC.Glue

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal

open CFSG.Blueprint

theorem row_M22_5 :
    KFactSporLocalRow .M22 5 :=
  row_of_zcw CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv
    (by rw [CFSG.Sporadic.Mathieu.card_M22]; norm_num) CertificateChecks.MZCK.zcw_m22_5 (by decide)

theorem row_M22_7 :
    KFactSporLocalRow .M22 7 :=
  row_of_zcw CFSG.Sporadic.Bridge.M22.nonempty_mulEquiv
    (by rw [CFSG.Sporadic.Mathieu.card_M22]; norm_num) CertificateChecks.MZCK.zcw_m22_7 (by decide)

theorem row_M23_5 :
    KFactSporLocalRow .M23 5 :=
  row_of_zcw CFSG.Sporadic.Bridge.M23.nonempty_mulEquiv
    (by rw [CFSG.Sporadic.Schreier.m23_card]; norm_num) CertificateChecks.MZCK.zcw_m23_5 (by decide)

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.FongSporLocal
