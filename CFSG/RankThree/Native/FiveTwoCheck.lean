module

public import CFSG.RankThree.Native.FiveTwoData
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF2
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsFp
public meta import CFSG.RankThree.Native.FiveTwoData
public meta import Certificates.Data.CFSGNative.SectionRank.F2
public meta import Certificates.Data.CFSGNative.SectionRank.F3
public meta import Certificates.Data.CFSGNative.SectionRank.Fp
import all CFSG.Blueprint.NativeSporadic
public import Certificates.Certificate8127
public meta import CFSG.LocalAnalysis.RankThreeEvenClassification.ComponentCore
public import CFSG.LocalAnalysis.RankThreeEvenClassification.ComponentCore
import Certificates.Kernel.FiveTwo.Glue

public section

namespace CFSG.RankThree.Native

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

theorem j3_commuting_two_five :
    ∃ z y : NativeSporadic.J3, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec2 80) j3FiveTwo CertificateChecks.KernelFT.j3

theorem co1_commuting_two_five :
    ∃ z y : NativeSporadic.Co1, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec2 24) co1FiveTwo CertificateChecks.KernelFT.co1

theorem co2_commuting_two_five :
    ∃ z y : NativeSporadic.Co2, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec2 22) co2FiveTwo CertificateChecks.KernelFT.co2

theorem co3_commuting_two_five :
    ∃ z y : NativeSporadic.Co3, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec2 22) co3FiveTwo CertificateChecks.KernelFT.co3

theorem hs_commuting_two_five :
    ∃ z y : NativeSporadic.HS, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec2 20) hsFiveTwo CertificateChecks.KernelFT.hs

theorem mcl_commuting_two_five :
    ∃ z y : NativeSporadic.McL, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec3 21) mclFiveTwo CertificateChecks.KernelFT.mcl

theorem hn_commuting_two_five :
    ∃ z y : NativeSporadic.HN, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (specP 5 133) hnFiveTwo CertificateChecks.KernelFT.hn

theorem suz_commuting_two_five :
    ∃ z y : NativeSporadic.Suz, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec3 64) suzFiveTwo CertificateChecks.KernelFT.suz

theorem ly_commuting_two_five :
    ∃ z y : NativeSporadic.Ly, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (specP 5 111) lyFiveTwo CertificateChecks.KernelFT.ly

theorem th_commuting_two_five :
    ∃ z y : NativeSporadic.Th, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec2 248) thFiveTwo CertificateChecks.KernelFT.th

theorem on_commuting_two_five :
    ∃ z y : NativeSporadic.ON, orderOf z = 2 ∧ orderOf y = 5 ∧ z * y = y * z :=
  OpsSpec.exists_of_fiveTwoCheck (spec3 154) onFiveTwo CertificateChecks.KernelFT.on

end CFSG.RankThree.Native
