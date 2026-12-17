module

public import CFSG.RankThree.PartTwo.Census.Sporadic.NotCharTwoFacts
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.Seed.McL
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import Certificates.Kernel.Census.NC2.McLFacts

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

theorem not_isCharTwoType_McL :
    ¬ CFSG.Assembly.IsCharTwoType NativeSporadic.McL :=
  not_isCharTwoType_of_nc2Facts CertificateChecks.KernelNC2.McL.facts (by
    rw [show Nat.card NativeSporadic.McL = 898128000 from CFSG.Sporadic.McL.card_McL,
      k32_factorization_two (show 898128000 = 2 ^ 7 * 7016625 by norm_num) (by norm_num)])

theorem excluded433_McL :
    Excluded433 (.sporadic .McL) :=
  excluded433_sporadic_of_not_isCharTwoType (T := NativeSporadic.Carrier .McL)
    CFSG.QuasithinUnique.SQTK.nonempty_mulEquiv_carrier_McL not_isCharTwoType_McL

end CFSG.RankThree.PartTwo.Census
