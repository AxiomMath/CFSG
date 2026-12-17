module

public import Certificates.Kernel.LocalComp.L39Arrs
public import Certificates.Kernel.Sporadic.RawGen
public import Certificates.Kernel.Sporadic.RawGenSchOJ
meta import Certificates.Kernel.LocalComp.L39Arrs
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000

#ks_rawchain_sl2_data CertificateChecks.KernelLC.L39.LT1 91 7 16 64 CFSG.EvenSmallLie.Child3.SelL39.t1S
  CertificateChecks.KernelLC.L39.t1BaseArr 2 CFSG.EvenSmallLie.Child3.SelL39.tWords
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT1 0 0 2
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT1 1 0 2
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT1 2 0 2
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT1 3 0 2
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT1 4 0 2
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT1 1 0 6
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT1 2 0 1
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT1 3 0 6
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT1 4 0 1
#ks_rawchain_sl2_osub CertificateChecks.KernelLC.L39.LT1
#ks_rawchain_sl2_scho CertificateChecks.KernelLC.L39.LT1 0 6
#ks_rawchain_sl2_joino CertificateChecks.KernelLC.L39.LT1

#ks_rawchain_sl2_data CertificateChecks.KernelLC.L39.LT 182 8 16 64 CFSG.EvenSmallLie.Child3.SelL39.tS
  CertificateChecks.KernelLC.L39.tBaseArr 2 CFSG.EvenSmallLie.Child3.SelL39.tWords
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT 0 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT 1 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT 2 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT 3 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LT 4 0 3
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT 1 0 6
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT 2 0 1
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT 3 0 6
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LT 4 0 1
#ks_rawchain_sl2_osub CertificateChecks.KernelLC.L39.LT
#ks_rawchain_sl2_scho CertificateChecks.KernelLC.L39.LT 0 6
#ks_rawchain_sl2_joino CertificateChecks.KernelLC.L39.LT

#ks_rawchain_sl2_data CertificateChecks.KernelLC.L39.LA 182 8 16 64 CFSG.EvenSmallLie.Child3.SelL39.autS
  CertificateChecks.KernelLC.L39.autBaseArr 4 CFSG.EvenSmallLie.Child3.SelL39.autWords
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LA 0 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LA 1 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LA 2 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LA 3 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LA 4 0 3
#ks_rawchain_sl2_lv CertificateChecks.KernelLC.L39.LA 5 0 3
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LA 1 0 6
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LA 2 0 1
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LA 3 0 6
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LA 4 0 1
#ks_rawchain_sl2_sch CertificateChecks.KernelLC.L39.LA 5 0 1
#ks_rawchain_sl2_osub CertificateChecks.KernelLC.L39.LA
#ks_rawchain_sl2_scho CertificateChecks.KernelLC.L39.LA 0 12
#ks_rawchain_sl2_joino CertificateChecks.KernelLC.L39.LA

#ks_rawchain CertificateChecks.KernelLC.L39.LS 182 8 16 CFSG.EvenSmallLie.Child3.SelL39.sylowS
  CertificateChecks.KernelLC.L39.sylowBaseArr 4 CFSG.EvenSmallLie.Child3.SelL39.sylowWords

end

namespace CertificateChecks.KernelHSStd.PumpU3
open CFSG.KC.Enum
open CFSG.KS
open CertificateChecks.KernelLC.L39
set_option maxRecDepth 400000

public theorem permLT : allN 7 (fun j => permOK 182 8 (mask 8) (182 * 8) (LT.S j) (LT.SI j)) = true := by
  quickRfl

end CertificateChecks.KernelHSStd.PumpU3
