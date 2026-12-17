module

public import CFSG.RankThree.PartTwo.Census.Sporadic.NotCharTwoFacts
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.Seed.Co3
import CFSG.Mathlib.Data.Nat.Factorization.Defs
import Certificates.Kernel.Census.NC2.Co3Facts

public section

namespace CFSG.RankThree.PartTwo.Census

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

theorem not_isCharTwoType_Co3 :
    ¬ CFSG.Assembly.IsCharTwoType NativeSporadic.Co3 :=
  not_isCharTwoType_of_nc2Facts CertificateChecks.KernelNC2.Co3.facts (by
    rw [show Nat.card NativeSporadic.Co3 = 495766656000 from CFSG.Sporadic.Co3.card_Co3,
      k32_factorization_two (show 495766656000 = 2 ^ 10 * 484147125 by norm_num) (by norm_num)])

theorem excluded433_Co3 :
    Excluded433 (.sporadic .Co3) :=
  excluded433_sporadic_of_not_isCharTwoType (T := NativeSporadic.Carrier .Co3)
    (fun _ => CFSG.QuasithinUnique.SQTK.nonempty_mulEquiv_carrier_Co3) not_isCharTwoType_Co3

end CFSG.RankThree.PartTwo.Census
